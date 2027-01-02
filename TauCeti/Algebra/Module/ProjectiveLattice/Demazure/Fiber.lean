/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.RingTheory.Filtration.Demazure.BaseChange
public import TauCeti.RingTheory.Flat.Quotient.Ideal
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Chains over the base changes of a fixed lattice

Let `Λ ⊆ Λ₀` be finite projective `B`-lattices in `B[1/n]^κ`, and let `f : B → B'` be a ring map
such that `n` is a nonzerodivisor of `B'`. The sublattices of the base change of `Λ₀` with a
Demazure filtration of type `μ` whose underlying lattice is the base change of `Λ` are the Demazure
filtrations of type `μ` of the module `B' ⊗ (Λ₀ ⧸ Λ)`
(`TauCeti.ProjectiveLattice.DemazureSublattice.fiberAwayNatCastEquiv`), because this module is the
quotient of the two base changes. The correspondence is natural in `B'`
(`TauCeti.ProjectiveLattice.DemazureSublattice.coe_fiberAwayNatCastEquiv_map`). So the fibre of the
map which forgets the filtration is a functor which depends only on the `B`-module `Λ₀ ⧸ Λ`.

For `B = W(S)` and `n = p` this describes the fibres of the Demazure resolution of the bounded
pieces of the Witt vector affine Grassmannian.

## Main definitions

* `TauCeti.ProjectiveLattice.DemazureSublattice.fiberAwayNatCastEquiv`: Demazure filtrations of
  `B' ⊗ (Λ₀ ⧸ Λ)` as points over the base change of `Λ`.

## Main results

* `TauCeti.ProjectiveLattice.DemazureSublattice.fiberEquiv_fiberAwayNatCastEquiv`: the filtration
  of the quotient of the base changes attached to a filtration of `B' ⊗ (Λ₀ ⧸ Λ)`.
* `TauCeti.ProjectiveLattice.DemazureSublattice.mem_step_fiberAwayNatCastEquiv_iff`,
  `TauCeti.ProjectiveLattice.DemazureSublattice.lTensor_mkQ_mem_fiberAwayNatCastEquiv_symm_N_iff`:
  the chain of lattices attached to a filtration, and the filtration attached to a chain.
* `TauCeti.ProjectiveLattice.DemazureSublattice.coe_fiberAwayNatCastEquiv_map`: naturality.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open Module TensorProduct

namespace TauCeti.ProjectiveLattice.DemazureSublattice

variable {B B' : Type*} [CommRing B] [CommRing B'] {n : ℕ} {κ : Type*} [Finite κ]
  [FaithfulSMul B' (Localization.Away (n : B'))] {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {Λ Λ₀ : ProjectiveLattice B (Localization.Away (n : B)) (κ → Localization.Away (n : B))}
  {Λ₀' : ProjectiveLattice B' (Localization.Away (n : B')) (κ → Localization.Away (n : B'))}
  (f : B →+* B') (h₀ : Λ₀.awayNatCastBaseChange f = Λ₀') (h : Λ ≤ Λ₀)

/-- **The points over the base change of a lattice.** For lattices `Λ ≤ Λ₀` over `B` and a ring map
`f : B →+* B'`, the points over `B'` whose lattice is the base change of `Λ` are the Demazure
filtrations of `B' ⊗[B] (Λ₀ ⧸ Λ)`. -/
noncomputable def fiberAwayNatCastEquiv :
    letI := f.toAlgebra
    ((Ideal.span {(n : B)}).map (algebraMap B B')).DemazureFiltration μ
        (B' ⊗[B] RelQuotient Λ₀ Λ) ≃
      {x : DemazureSublattice (Ideal.span {(n : B')}) μ Λ₀' //
        x.lattice = Λ.awayNatCastBaseChange f} :=
  letI := f.toAlgebra
  h₀ ▸ (Ideal.DemazureFiltration.congr (Ideal.map_span_natCast _ n)
    (relQuotientAwayNatCastBaseChangeEquiv f h)).trans
      (fiberEquiv (awayNatCastBaseChange_mono f h)).symm

/-- The point attached to a filtration `F` of `B' ⊗ (Λ₀ ⧸ Λ)` is the base change of `Λ` with the
transport of `F` along the isomorphism of this module with the quotient of the base changes. -/
@[simp]
theorem fiberEquiv_fiberAwayNatCastEquiv :
    letI := f.toAlgebra
    ∀ F : ((Ideal.span {(n : B)}).map (algebraMap B B')).DemazureFiltration μ
        (B' ⊗[B] RelQuotient Λ₀ Λ),
      fiberEquiv (awayNatCastBaseChange_mono f h) (fiberAwayNatCastEquiv f rfl h F) =
        Ideal.DemazureFiltration.congr (Ideal.map_span_natCast _ n)
          (relQuotientAwayNatCastBaseChangeEquiv f h) F := by
  let := f.toAlgebra
  intro F
  rw [fiberAwayNatCastEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- A vector lies in the `i`-th member of the chain attached to a filtration `F` of
`B' ⊗ (Λ₀ ⧸ Λ)` exactly when it is the image in `B'[1/n]^κ` of an element of `B' ⊗ Λ₀` whose class
lies in `F.N i`. -/
theorem mem_step_fiberAwayNatCastEquiv_iff :
    letI := f.toAlgebra
    ∀ (F : ((Ideal.span {(n : B)}).map (algebraMap B B')).DemazureFiltration μ
        (B' ⊗[B] RelQuotient Λ₀ Λ)) {i : ℕ} {v : κ → Localization.Away (n : B')},
      v ∈ (fiberAwayNatCastEquiv f h₀ h F).val.step i ↔
        ∃ z : B' ⊗[B] Λ₀.toSubmodule, (Submodule.mkQ _).lTensor B' z ∈ F.N i ∧
          (Λ₀.awayNatCastBaseChangeEquiv f z : κ → Localization.Away (n : B')) = v := by
  subst h₀
  let := f.toAlgebra
  intro F i v
  rw [fiberAwayNatCastEquiv, Equiv.trans_apply, coe_fiberEquiv_symm_apply, mem_step_iff]
  -- Both sides say that the class of `v` comes from `F.N i`.
  have key (z : B' ⊗[B] Λ₀.toSubmodule) :
      (Submodule.Quotient.mk (Λ₀.awayNatCastBaseChangeEquiv f z) : RelQuotient _ _) ∈
        (Ideal.DemazureFiltration.congr (Ideal.map_span_natCast _ n)
          (relQuotientAwayNatCastBaseChangeEquiv f h) F).N i ↔
        (Submodule.mkQ _).lTensor B' z ∈ F.N i := by
    rw [← relQuotientAwayNatCastBaseChangeEquiv_lTensor_mkQ f h,
      Ideal.DemazureFiltration.apply_mem_congr_N_iff]
  constructor
  · rintro ⟨hv, hv'⟩
    obtain ⟨z, hz⟩ := (Λ₀.awayNatCastBaseChangeEquiv f).surjective ⟨v, hv⟩
    exact ⟨z, (key z).1 (hz ▸ hv'), congrArg Subtype.val hz⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Subtype.property _, (key z).2 hz⟩

/-- The class of `z ∈ B' ⊗ Λ₀` lies in the `i`-th step of the filtration attached to a point `x`
over the base change of `Λ` exactly when the image of `z` in `B'[1/n]^κ` lies in the `i`-th member
of the chain of `x`. -/
theorem lTensor_mkQ_mem_fiberAwayNatCastEquiv_symm_N_iff :
    letI := f.toAlgebra
    ∀ (x : {x : DemazureSublattice (Ideal.span {(n : B')}) μ Λ₀' //
        x.lattice = Λ.awayNatCastBaseChange f}) {i : ℕ} {z : B' ⊗[B] Λ₀.toSubmodule},
      (Submodule.mkQ _).lTensor B' z ∈ ((fiberAwayNatCastEquiv f h₀ h).symm x).N i ↔
        (Λ₀.awayNatCastBaseChangeEquiv f z : κ → Localization.Away (n : B')) ∈ x.val.step i := by
  let := f.toAlgebra
  intro x i z
  obtain ⟨F, rfl⟩ := (fiberAwayNatCastEquiv f h₀ h).surjective x
  rw [Equiv.symm_apply_apply, mem_step_fiberAwayNatCastEquiv_iff]
  refine ⟨fun hz ↦ ⟨z, hz, rfl⟩, ?_⟩
  rintro ⟨w, hw, hwz⟩
  rwa [← (Λ₀.awayNatCastBaseChangeEquiv f).injective (Subtype.ext hwz)]

/-- **The points over the base changes of `Λ` are natural.** Let `φ : B' → B''` be a map of
`B`-algebras, for the algebra structures defined by `f : B →+* B'` and `f' : B →+* B''`. The point
attached to the base change along `φ` of a filtration `F` is the base change along `φ` of the point
attached to `F`. -/
theorem coe_fiberAwayNatCastEquiv_map {B'' : Type*} [CommRing B'']
    [FaithfulSMul B'' (Localization.Away (n : B''))]
    {Λ₀'' : ProjectiveLattice B'' (Localization.Away (n : B'')) (κ → Localization.Away (n : B''))}
    (f' : B →+* B'') (h₀' : Λ₀.awayNatCastBaseChange f' = Λ₀'') :
    letI := f.toAlgebra
    letI := f'.toAlgebra
    ∀ (φ : B' →ₐ[B] B'') (F : ((Ideal.span {(n : B)}).map (algebraMap B B')).DemazureFiltration μ
        (B' ⊗[B] RelQuotient Λ₀ Λ)),
      (fiberAwayNatCastEquiv f' h₀' h
          (F.map φ Ideal.span_natCast_subtype_lTensor_injective)).val =
        (fiberAwayNatCastEquiv f h₀ h F).val.awayNatCastBaseChange (φ : B' →+* B'')
          (by
            rw [← h₀, ← h₀', ← ProjectiveLattice.awayNatCastBaseChange_comp]
            exact congrArg Λ₀.awayNatCastBaseChange φ.comp_algebraMap) := by
  let := f.toAlgebra
  let := f'.toAlgebra
  intro φ F
  have hB : Function.Injective ((Ideal.span {(n : B)}).subtype.lTensor B'') :=
    Ideal.span_natCast_subtype_lTensor_injective
  let x := (fiberAwayNatCastEquiv f h₀ h F).val
  have hx : x.lattice = Λ.awayNatCastBaseChange f := (fiberAwayNatCastEquiv f h₀ h F).property
  have hf : (φ : B' →+* B'').comp f = f' := φ.comp_algebraMap
  have hΛ : Λ.awayNatCastBaseChange f' = x.lattice.awayNatCastBaseChange (φ : B' →+* B'') := by
    rw [hx, ← ProjectiveLattice.awayNatCastBaseChange_comp]
    simp only [hf]
  have hE := awayNatCastBaseChangeEquiv_rTensor f f' Λ₀ φ
  -- The `B''`-linear maps from `B'' ⊗ Λ₀` to `B'' ⊗ (Λ₀ ⧸ Λ)` and to `B''[1/n]^κ`.
  let L : B'' ⊗[B] Λ₀.toSubmodule →ₗ[B''] B'' ⊗[B] RelQuotient Λ₀ Λ :=
    AlgebraTensorModule.lTensor B'' B'' (Submodule.mkQ _)
  have hL (z) : L z = (Submodule.mkQ _).lTensor B'' z :=
    congrFun (AlgebraTensorModule.coe_lTensor ..) z
  let E := (Λ₀.awayNatCastBaseChange f').toSubmodule.subtype ∘ₗ
    (Λ₀.awayNatCastBaseChangeEquiv f').toLinearMap
  ext i v
  rw [mem_step_fiberAwayNatCastEquiv_iff, step_awayNatCastBaseChange]
  constructor
  · rintro ⟨z, hz, rfl⟩
    -- The elements of `B'' ⊗ Λ₀` whose image lies in the base change of `x.step i`.
    let M := (Submodule.span B'' ((Localization.awayNatCastMap n (φ : B' →+* B'')).compLeft κ ''
      x.step i)).comap E
    -- They contain the kernel of `L`, which maps onto the base change of `Λ`.
    have hker : LinearMap.ker L ≤ M := by
      intro w hw
      have hw' := (lTensor_mkQ_eq_zero_iff f' h).1 ((hL w).symm.trans hw)
      rw [hΛ, toSubmodule_awayNatCastBaseChange] at hw'
      exact Submodule.span_mono (Set.image_mono (x.lattice_le_step i)) hw'
    suffices h : (F.map φ hB).N i ≤ M.map L from
      (Submodule.comap_map_eq_self hker).le (h ((hL z).symm ▸ hz))
    rw [Ideal.DemazureFiltration.map_N, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective B' (Submodule.mkQ_surjective _) m
    refine ⟨φ.toLinearMap.rTensor _ w, ?_, (hL _).trans (LinearMap.lTensor_rTensor_comm ..)⟩
    exact Submodule.subset_span
      ⟨_, (mem_step_fiberAwayNatCastEquiv_iff f h₀ h F).2 ⟨w, hm, rfl⟩, (hE w).symm⟩
  · refine fun hv ↦ Submodule.span_le (p := (((F.map φ hB).N i).comap L).map E).2 ?_ hv
    rintro _ ⟨_, hv, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_step_fiberAwayNatCastEquiv_iff f h₀ h F).1 hv
    refine ⟨φ.toLinearMap.rTensor _ z, ?_, hE z⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hL, LinearMap.lTensor_rTensor_comm]
    exact Ideal.DemazureFiltration.rTensor_mem_map_N hz

end TauCeti.ProjectiveLattice.DemazureSublattice
