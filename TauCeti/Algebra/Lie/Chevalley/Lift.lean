/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Serre
public import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.ExtendIdeal

/-!
# Homomorphisms out of a Chevalley Lie algebra over a field of characteristic zero

Let `P` be a finite root datum over `ℤ` with base `b`, a table `c` of Chevalley constants and
finitely generated cocharacter lattice `Y`, and let `K` be a field of characteristic zero. The Lie
algebra `K ⊗ ChevalleyLieAlgebra c` contains the whole of `K ⊗ Y` as its Cartan part, so it is
reductive but in general not semisimple. Let `L'` be a Lie algebra over `K`. This file constructs
homomorphisms from `K ⊗ ChevalleyLieAlgebra c` to `L'` from generators and relations: a `ℤ`-linear
map `θ : Y → L'` with commuting values, and elements `Eᵢ`, `Fᵢ` for the simple roots, such that
`Eᵢ` and `Fᵢ` have weights `αᵢ` and `-αᵢ` for `θ`, and `θ hᵢ`, `Eᵢ`, `Fᵢ` satisfy Serre's relations.

## Main definitions

* `RootPairing.Base.chevalleyLift`: the homomorphism defined by `θ`, `E`, `F`.

## Main results

* `RootPairing.Base.chevalleyLift_cartan`, `RootPairing.Base.chevalleyLift_root` and
  `RootPairing.Base.chevalleyLift_root_neg`: its values on the generators.
* `RootPairing.Base.chevalley_hom_ext`: a homomorphism is determined by these values.

## References

* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §18
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
-/

public section

open LieAlgebra Module Set TauCeti TensorProduct
open RootPairing.ChevalleyLieAlgebra
open scoped Matrix

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} (b : P.Base) (c : P.ChevalleyConstants)
  {K : Type*} [Field K] [CharZero K] {L' : Type*} [LieRing L'] [LieAlgebra K L']

local notation "A₀" => K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c
local notation "cartanK" => LinearMap.baseChange K (cartan c)

/-- **Two homomorphisms out of the Chevalley Lie algebra over `K` agree if they agree on the
Cartan vectors and on the root vectors of the simple roots and their negatives.** -/
theorem chevalley_hom_ext {g₁ g₂ : A₀ →ₗ⁅K⁆ L'}
    (hc : ∀ y, g₁ (1 ⊗ₜ cartan c y) = g₂ (1 ⊗ₜ cartan c y))
    (he : ∀ i : b.support, g₁ (1 ⊗ₜ ChevalleyLieAlgebra.root c i) =
      g₂ (1 ⊗ₜ ChevalleyLieAlgebra.root c i))
    (hf : ∀ i : b.support, g₁ (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm i i)) =
      g₂ (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm i i))) : g₁ = g₂ := by
  classical
  let I := derivedSeries K A₀ 1
  have h : (g₁.comp I.incl).comp (b.serreDerivedEquiv c K).toLieHom =
      (g₂.comp I.incl).comp (b.serreDerivedEquiv c K).toLieHom :=
    serre_hom_ext (fun i ↦ by simpa using he i) fun i ↦ by simpa using hf i
  have hI (x : I) : g₁ x = g₂ x := by
    simpa using DFunLike.congr_fun h ((b.serreDerivedEquiv c K).symm x)
  have := baseChange_linearMap_ext (c := c) (A := K) (f := g₁.toLinearMap) (g := g₂.toLinearMap)
    hc fun i ↦ by simpa using hI (c.derivedRoot K i)
  exact LieHom.ext fun x ↦ LinearMap.congr_fun this x

variable [DecidableEq b.support] {θ : Y →ₗ[ℤ] L'} {E F : b.support → L'}

/-- The map on the derived ideal. -/
private noncomputable def derivedLift
    (hS : IsSerreSystem K b.cartanMatrixᵀ (fun i ↦ θ (P.coroot i)) E F) :
    derivedSeries K A₀ 1 →ₗ⁅K⁆ L' :=
  (serreLift hS).comp (b.serreDerivedEquiv c K).symm.toLieHom

section DerivedLift

variable (hS : IsSerreSystem K b.cartanMatrixᵀ (fun i ↦ θ (P.coroot i)) E F) (i : b.support)

omit i in
private theorem derivedLift_apply (x : derivedSeries K A₀ 1) :
    b.derivedLift c hS x = serreLift hS ((b.serreDerivedEquiv c K).symm x) := rfl

private theorem derivedLift_coroot :
    b.derivedLift c hS (c.derivedCoroot K i) = θ (P.coroot i) := by
  rw [derivedLift_apply, ← b.serreDerivedEquiv_serreH c K i, LieEquiv.symm_apply_apply,
    serreLift_serreH]

private theorem derivedLift_root : b.derivedLift c hS (c.derivedRoot K i) = E i := by
  rw [derivedLift_apply, ← b.serreDerivedEquiv_serreE c K i, LieEquiv.symm_apply_apply,
    serreLift_serreE]

private theorem derivedLift_root_neg :
    b.derivedLift c hS (c.derivedRoot K (P.reflectionPerm i i)) = F i := by
  rw [derivedLift_apply, ← b.serreDerivedEquiv_serreF c K i, LieEquiv.symm_apply_apply,
    serreLift_serreF]

end DerivedLift

/-! ### The Cartan part -/

omit [CharZero K] [Module.Finite ℤ Y] in
/-- The linear extension of `θ` to `K ⊗ Y` has commuting values. -/
private theorem lie_liftBaseChange (hθ : ∀ y z, ⁅θ y, θ z⁆ = 0) (s t : K ⊗[ℤ] Y) :
    ⁅θ.liftBaseChange K s, θ.liftBaseChange K t⁆ = 0 := by
  induction s using TensorProduct.inductionOn with
  | add s s' h h' => rw [map_add, add_lie, h, h', add_zero]
  | tmul a y =>
    induction t using TensorProduct.inductionOn with
    | add t t' h h' => rw [map_add, lie_add, h, h', add_zero]
    | tmul b z =>
      rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, smul_lie, lie_smul, hθ,
        smul_zero, smul_zero]

variable (hθ : ∀ y z, ⁅θ y, θ z⁆ = 0)
  (hS : IsSerreSystem K b.cartanMatrixᵀ (fun i ↦ θ (P.coroot i)) E F)
  (hE : ∀ y (i : b.support), ⁅θ y, E i⁆ = P.toLinearMap (P.root i) y • E i)
  (hF : ∀ y (i : b.support), ⁅θ y, F i⁆ = -(P.toLinearMap (P.root i) y • F i))

include hE hF in
private theorem derivedLift_lie (t : K ⊗[ℤ] Y) (x : derivedSeries K A₀ 1) :
    b.derivedLift c hS ⁅cartanK t, x⁆ = ⁅θ.liftBaseChange K t, b.derivedLift c hS x⁆ := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, add_lie, add_lie, map_add, hs, ht]
  | tmul a y =>
    have hx : x ∈ LieSubalgebra.lieSpan K (derivedSeries K A₀ 1)
        (range (b.chevalleyLieBasis c K).e ∪ range (b.chevalleyLieBasis c K).f) :=
      (b.chevalleyLieBasis c K).span_ef ▸ LieSubalgebra.mem_top x
    -- The bracket with a Cartan vector on a root vector of the derived ideal.
    have hr (i : ι) : ⁅cartanK (a ⊗ₜ y), c.derivedRoot K i⁆ =
        a • P.toLinearMap (P.root i) y • c.derivedRoot K i := by
      rw [← c.tmul_cartan_lie_derivedRoot K y i, ← smul_lie, smul_tmul', smul_eq_mul, mul_one,
        LinearMap.baseChange_tmul]
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [chevalleyLieBasis_e, hr, map_smul, map_zsmul, derivedLift_root,
          LinearMap.liftBaseChange_tmul, smul_lie, hE]
      · rw [chevalleyLieBasis_f, hr, map_smul, map_zsmul, derivedLift_root_neg,
          LinearMap.liftBaseChange_tmul, smul_lie, hF, root_reflectionPerm, reflection_apply_self,
          map_neg, LinearMap.neg_apply, neg_smul]
    | zero => rw [lie_zero, map_zero, lie_zero]
    | add x x' _ _ hx hx' => rw [lie_add, map_add, map_add, lie_add, hx, hx']
    | smul r x _ hx => rw [lie_smul, map_smul, map_smul, lie_smul, hx]
    | lie x x' _ _ hx hx' =>
      have h : ⁅cartanK (a ⊗ₜ y), ⁅x, x'⁆⁆ =
          ⁅⁅cartanK (a ⊗ₜ y), x⁆, x'⁆ + ⁅x, ⁅cartanK (a ⊗ₜ y), x'⁆⁆ :=
        Subtype.ext (leibniz_lie (cartanK (a ⊗ₜ y)) (x : A₀) (x' : A₀))
      rw [h, map_add, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, hx, hx']
      exact (leibniz_lie _ _ _).symm

private theorem liftBaseChange_eq_derivedLift (t : K ⊗[ℤ] Y) (x : derivedSeries K A₀ 1)
    (h : cartanK t = x) : θ.liftBaseChange K t = b.derivedLift c hS x := by
  let D := (derivedSeries K A₀ 1).toSubmodule
  -- The elements of `K ⊗ Y` on which the two maps are defined and agree.
  let W : Submodule K (K ⊗[ℤ] Y) := ((LinearMap.eqLocus (cartanK ∘ₗ .fst K _ D)
    (D.subtype ∘ₗ .snd K _ D)) ⊓ LinearMap.eqLocus (θ.liftBaseChange K ∘ₗ .fst K _ D)
    ((b.derivedLift c hS : derivedSeries K A₀ 1 →ₗ[K] L') ∘ₗ .snd K _ D)).map (.fst K _ D)
  have hW {i : ι} : (1 : K) ⊗ₜ[ℤ] P.coroot i ∈ W := by
    have hle : Submodule.span ℤ (P.coroot '' b.support) ≤
        (W.restrictScalars ℤ).comap (TensorProduct.mk ℤ K Y 1) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨(1 ⊗ₜ P.coroot i, c.derivedCoroot K i), ⟨?_, ?_⟩, rfl⟩
      · simp
      · simpa using (b.derivedLift_coroot c hS ⟨i, hi⟩).symm
    exact hle (b.coroot_mem_span_int i)
  have ht : t ∈ W := by
    have ht' : t ∈ Submodule.span K (range fun i ↦ (1 : K) ⊗ₜ[ℤ] P.coroot i) := by
      simpa using (mem_derivedSeries_one_iff c K (cartanK t)).mp (h ▸ x.property)
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hW) ht'
  obtain ⟨⟨t', x'⟩, ⟨h₁, h₂⟩, rfl⟩ := ht
  have hx : x' = x := Subtype.ext (h₁.symm.trans h)
  exact hx ▸ h₂

/-- **The homomorphism out of the Chevalley Lie algebra over `K`** sending the Cartan vector of `y`
to `θ y`, and the root vectors of the simple roots and their negatives to the `Eᵢ` and `Fᵢ`. The
hypotheses are that the `θ y` commute, that `Eᵢ` and `Fᵢ` have weights `αᵢ` and `-αᵢ` for `θ`, and
that `θ hᵢ`, `Eᵢ`, `Fᵢ` satisfy Serre's relations for the transpose of `b.cartanMatrix`, where `hᵢ`
is the simple coroot. The relations of `IsSerreSystem` on the brackets with `θ hᵢ` follow from the
other hypotheses; the predicate is used because Serre's presentation is stated with it. -/
noncomputable def chevalleyLift : A₀ →ₗ⁅K⁆ L' :=
  (b.derivedLift c hS).extendIdeal (range_baseChange_cartan_sup_derivedSeries_one c K)
    (baseChange_cartan_lie_cartan c K) (lie_liftBaseChange hθ)
    (b.liftBaseChange_eq_derivedLift c hS)
    (b.derivedLift_lie c hS hE hF)

@[simp]
theorem chevalleyLift_cartan (y : Y) :
    b.chevalleyLift c hθ hS hE hF (1 ⊗ₜ cartan c y) = θ y := by
  have h : (1 : K) ⊗ₜ[ℤ] cartan c y = cartanK (1 ⊗ₜ y) := by simp
  rw [h]
  exact (LieHom.extendIdeal_apply ..).trans (by simp)

@[simp]
theorem chevalleyLift_root (i : b.support) :
    b.chevalleyLift c hθ hS hE hF (1 ⊗ₜ ChevalleyLieAlgebra.root c i) = E i := by
  rw [← ChevalleyConstants.coe_derivedRoot]
  exact (LieHom.extendIdeal_apply_ideal ..).trans (b.derivedLift_root c hS i)

@[simp]
theorem chevalleyLift_root_neg (i : b.support) :
    b.chevalleyLift c hθ hS hE hF (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm i i)) =
      F i := by
  rw [← ChevalleyConstants.coe_derivedRoot]
  exact (LieHom.extendIdeal_apply_ideal ..).trans (b.derivedLift_root_neg c hS i)

end RootPairing.Base
