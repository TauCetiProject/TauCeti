/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalProperties.Exactness
public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.LinearAlgebra.ExteriorPower.Localization
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Duality of complementary exterior powers

Let `M` be a finite projective module of constant rank `k + l` over a commutative ring `R`. The
wedge product `⋀ᵏ M × ⋀ˡ M → ⋀ᵏ⁺ˡ M` lands in the top exterior power, which is an invertible
module, and it identifies each exterior power with the linear maps from the complementary one
into the top one:

`⋀ᵏ M ≃ Hom(⋀ˡ M, ⋀ᵏ⁺ˡ M)`, `x ↦ (y ↦ x ∧ y)`.

For a free module this is Mathlib's perfectness of the wedge pairing
(`exteriorPower.instIsPerfPairWedgePairing`) after a trivialisation of the top exterior power. A
projective module of constant rank need not be free (an invertible ideal of a Dedekind domain is
the case `k + l = 1`) and its top exterior power need not be trivial, so the statement is made
with the top exterior power itself as target. The general case reduces to the free one: exterior
powers and, for finitely presented sources, modules of linear maps commute with localization, and
at a maximal ideal a finite projective module is free of the same rank.

The constant-rank hypothesis cannot be dropped: for a nonzero ring `R`, the `R × R`-module
`M = R × 0` is projective of rank `1` and `0` at the two factors, and for `k = 0`, `l = 1` the
wedge map `⋀⁰ M = R × R → Hom(⋀¹ M, ⋀¹ M) ≅ R × 0` is not injective.

This is the module-theoretic input to the duality `⋀ᵏ ρ ≅ (⋀ˡ ρ)^∨ ⊗ det ρ` of exterior powers of
a representation on a finite projective module of rank `k + l`.

## Main results

* `exteriorPower.bijective_wedge_of_finrank_eq`: the wedge product identifies `⋀ᵏ M` with
  `Hom(⋀ˡ M, ⋀ᵏ⁺ˡ M)` for a finite free module of rank `k + l`.
* `exteriorPower.bijective_wedge_of_rankAtStalk_eq`: the same for a finite projective module of
  constant rank `k + l`.
* `exteriorPower.wedgeEquiv`: the resulting linear equivalence.
* `IsBaseChange.wedge_exteriorPowerEquiv_one_tmul`: the scalar-extension comparison of exterior
  powers commutes with the wedge product.

## References

* N. Bourbaki, *Algebra I*, Chapter III, §11, no. 11 (duality in the exterior algebra of a
  finite projective module).
-/

public section

open Module TensorProduct

namespace IsBaseChange

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N] {f : M →ₗ[R] N}

/-- The scalar-extension comparison of exterior powers commutes with the wedge product:
`1 ⊗ x ∧ 1 ⊗ y = 1 ⊗ (x ∧ y)`. -/
theorem wedge_exteriorPowerEquiv_one_tmul (h : IsBaseChange A f) {k l : ℕ} (x : ⋀[R]^k M)
    (y : ⋀[R]^l M) :
    exteriorPower.wedge A N k l (h.exteriorPowerEquiv k (1 ⊗ₜ x))
        (h.exteriorPowerEquiv l (1 ⊗ₜ y)) =
      h.exteriorPowerEquiv (k + l) (1 ⊗ₜ exteriorPower.wedge R M k l x y) := by
  induction exteriorPower.mem_span_ιMulti x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction exteriorPower.mem_span_ιMulti y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      simp only [exteriorPower.wedge_ιMulti, exteriorPowerEquiv_tmul_ιMulti, one_smul]
      congr 1
      ext i
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp
    | zero => simp only [tmul_zero, map_zero]
    | add y y' _ _ hy hy' => simp only [tmul_add, map_add, hy, hy']
    | smul a y _ hy =>
      simp only [map_smul, tmul_smul, ← algebraMap_smul A a, hy]
  | zero => simp only [tmul_zero, map_zero, LinearMap.zero_apply]
  | add x x' _ _ hx hx' => simp only [tmul_add, map_add, LinearMap.add_apply, hx, hx']
  | smul a x _ hx =>
    simp only [map_smul, tmul_smul, ← algebraMap_smul A a, LinearMap.smul_apply, hx]

end IsBaseChange

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For a finite free module of rank `k + l`, the wedge product identifies `⋀ᵏ M` with the linear
maps `⋀ˡ M → ⋀ᵏ⁺ˡ M`. -/
theorem bijective_wedge_of_finrank_eq [Module.Free R M] [Module.Finite R M] {k l : ℕ}
    (h : finrank R M = k + l) : Function.Bijective (wedge R M k l) := by
  cases subsingleton_or_nontrivial R with
  | inl _ =>
    have : Subsingleton (⋀[R]^k M) := Module.subsingleton R _
    have : Subsingleton (⋀[R]^l M →ₗ[R] ⋀[R]^(k + l) M) := Module.subsingleton R _
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | inr _ =>
    -- Trivialise the top exterior power and use the perfectness of the wedge pairing.
    have h1 : finrank R (⋀[R]^(k + l) M) = 1 := by rw [finrank_eq, h, Nat.choose_self]
    let vol : ⋀[R]^(k + l) M ≃ₗ[R] R :=
      (Module.finBasisOfFinrankEq R _ h1).equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)
    -- The pairing is stated in degree `finrank R M`; transport it to degree `k + l`.
    have hp : (wedgePairing ((LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[R]^d M) h)).trans vol)
        ((rfl : k + l = k + l).trans h.symm)).IsPerfPair := inferInstance
    rw [wedgePairing_eq_compr₂_of_finrank_eq (k + l) h rfl vol] at hp
    have hw : wedge R M k l = (LinearEquiv.congrRight vol.symm).toLinearMap ∘ₗ
        (wedge R M k l).compr₂ vol.toLinearMap := by
      ext x y
      simp
    rw [hw]
    exact (LinearEquiv.congrRight vol.symm).bijective.comp hp.bijective_left

/-- **Duality of complementary exterior powers.** For a finite projective module `M` of constant
rank `k + l`, the wedge product identifies `⋀ᵏ M` with the linear maps `⋀ˡ M → ⋀ᵏ⁺ˡ M` into the
top exterior power. -/
theorem bijective_wedge_of_rankAtStalk_eq [Module.Finite R M] [Module.Projective R M] {k l : ℕ}
    (h : ∀ p, rankAtStalk (R := R) M p = k + l) : Function.Bijective (wedge R M k l) := by
  -- Localize at each maximal ideal `P` by scalar extension to `Rₚ P`, where `Mₚ P` is free.
  let Rₚ (P : Ideal R) [P.IsMaximal] := Localization.AtPrime P
  let Mₚ (P : Ideal R) [P.IsMaximal] := Localization.AtPrime P ⊗[R] M
  let hb (P : Ideal R) [P.IsMaximal] := TensorProduct.isBaseChange R M (Rₚ P)
  let e (P : Ideal R) [P.IsMaximal] (d : ℕ) : ⋀[R]^d M →ₗ[R] ⋀[Rₚ P]^d (Mₚ P) :=
    ((hb P).exteriorPowerEquiv d).toLinearMap.restrictScalars R ∘ₗ TensorProduct.mk R (Rₚ P) _ 1
  have he (P : Ideal R) [P.IsMaximal] (d : ℕ) : IsLocalizedModule P.primeCompl (e P d) :=
    (isLocalizedModule_iff_isBaseChange P.primeCompl (Rₚ P) _).mpr ((hb P).exteriorPower d)
  -- Linear maps out of the finitely presented `⋀ˡ M` localize to linear maps over `Rₚ P`.
  have : Module.FinitePresentation R (⋀[R]^l M) := Module.finitePresentation_of_projective _ _
  let E (P : Ideal R) [P.IsMaximal] :=
    IsLocalizedModule.mapExtendScalars P.primeCompl (e P l) (e P (k + l)) (Rₚ P)
  have hE (P : Ideal R) [P.IsMaximal] : IsLocalizedModule P.primeCompl (E P) :=
    have := he P l
    have := he P (k + l)
    Module.FinitePresentation.isLocalizedModule_mapExtendScalars _ _ _ _
  -- The localization instances depend on the maximal ideal, so they are passed explicitly.
  refine @bijective_of_isLocalized_maximal R _ _ _ _ _ _ _ (fun P _ ↦ ⋀[Rₚ P]^k (Mₚ P)) _ _
    (fun P _ ↦ e P k) (fun P _ ↦ he P k)
    (fun P _ ↦ ⋀[Rₚ P]^l (Mₚ P) →ₗ[Rₚ P] ⋀[Rₚ P]^(k + l) (Mₚ P)) _ _ (fun P _ ↦ E P)
    (fun P _ ↦ hE P) (wedge R M k l) fun P _ ↦ ?_
  have := he P l
  have := he P (k + l)
  have := hE P
  have hwe (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
      wedge (Rₚ P) (Mₚ P) k l (e P k x) (e P l y) = e P (k + l) (wedge R M k l x y) :=
    (hb P).wedge_exteriorPowerEquiv_one_tmul x y
  -- The localized map is the wedge product of `Mₚ P`.
  have hmap : IsLocalizedModule.map P.primeCompl (e P k) (E P) (wedge R M k l) =
      (wedge (Rₚ P) (Mₚ P) k l).restrictScalars R := by
    refine IsLocalizedModule.linearMap_ext P.primeCompl (e P k) (E P) ?_
    rw [IsLocalizedModule.map_comp]
    refine LinearMap.ext fun x ↦ LinearMap.restrictScalars_injective (S := Rₚ P) R
      (IsLocalizedModule.linearMap_ext P.primeCompl (e P l) (e P (k + l)) ?_)
    refine LinearMap.ext fun y ↦ ?_
    simp [E, hwe]
  have : Module.Free (Rₚ P) (Mₚ P) := Module.free_of_flat_of_isLocalRing
  have hfin : finrank (Rₚ P) (Mₚ P) = k + l := by
    rw [← rankAtStalk_eq_finrank_tensorProduct (p := ⟨P, inferInstance⟩)]
    exact h _
  rw [hmap, LinearMap.coe_restrictScalars]
  exact bijective_wedge_of_finrank_eq hfin

/-- **Duality of complementary exterior powers**, `⋀ᵏ M ≃ Hom(⋀ˡ M, ⋀ᵏ⁺ˡ M)`, `x ↦ (y ↦ x ∧ y)`,
for a finite projective module `M` of constant rank `k + l`. -/
noncomputable def wedgeEquiv [Module.Finite R M] [Module.Projective R M] {k l : ℕ}
    (h : ∀ p, rankAtStalk (R := R) M p = k + l) :
    ⋀[R]^k M ≃ₗ[R] (⋀[R]^l M →ₗ[R] ⋀[R]^(k + l) M) :=
  LinearEquiv.ofBijective (wedge R M k l) (bijective_wedge_of_rankAtStalk_eq h)

@[simp]
theorem wedgeEquiv_apply [Module.Finite R M] [Module.Projective R M] {k l : ℕ}
    (h : ∀ p, rankAtStalk (R := R) M p = k + l) (x : ⋀[R]^k M) :
    wedgeEquiv h x = wedge R M k l x :=
  (rfl)

end exteriorPower
