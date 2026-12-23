/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.GaloisAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RepresentationTheory.HeckeOperator.Pullback
import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction.PrimeOrder

/-!
# The Galois action on the split Hecke operators

Let `E'/E` be CM fields, `σ ∈ Gal(E'/E)`, and `u` a split place of `E'` such that `σ⁻¹ • u` is
split. For a representation `ρ` of the finite adelic unitary group `G_f(E')`, the Hecke operator
`T_{σ⁻¹ • u, j}` of `ρ ∘ σ` agrees with the Hecke operator `T_{u,j}` of `ρ` on the vectors
spherical at `u`. So a linear map `t` with `t ∘ ρ(g) = ρ(σ g) ∘ t` carries `T_{σ⁻¹ • u, j}` to
`T_{u,j}`; this is how the eigenvalues of a form at the places above a place of `E` are compared
in the weak base change of §5.9 of `ShortGRH/GaloisRepresentationsOfUnitaryEigenforms/README.md`.

## Main results

* `Representation.splitHeckeOperator_comp_galoisAction_apply`: `T_{σ⁻¹ • u, j}` for `ρ ∘ σ` is
  `T_{u,j}` for `ρ` on vectors spherical at `u`.
* `Representation.map_splitHeckeOperator_of_twist`: a linear map that turns `ρ(g)` into `ρ(σ g)`
  carries `T_{σ⁻¹ • u, j}` to `T_{u,j}`.
* `Representation.eq_of_twist_splitHeckeOperator`: if `σ` generates `Gal(E'/E)`, such a map
  forces any quantity that is equal at `u` and `v` whenever it intertwines the Hecke operators at
  `u` and `v` to be equal at all places above a place `w` of `E`.

## Provenance

Adapted from `New.map_heckeSplit_comap` and `New.apply_eq_of_twist_heckeSplit` in
`src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean` and `New.heckeSplit_comp_baseChangeGf`
in `src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn Matrix
  TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise

variable {E E' : Type*} [Field E] [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E']
  {n : ℕ}

namespace Representation

variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E' (Fin n)) W}

/-- A ring isomorphism carries `minusculeDiag π n j` to `minusculeDiag (f π) n j`. -/
private theorem map_minusculeDiag_ringEquiv {K L : Type*} [Field K] [Field L] (f : K ≃+* L)
    (π : Kˣ) (j : ℕ) :
    GeneralLinearGroup.map (f : K →+* L) (minusculeDiag π n j) =
      minusculeDiag (Units.map ((f : K →+* L) : K →* L) π) n j := by
  rw [minusculeDiag_def, minusculeDiag_def, map_diagGL]
  congr 1
  funext i
  split_ifs <;> simp

/-- **Split Hecke operators and the Galois action.** On vectors spherical at the split place `u`,
the Hecke operator `T_{σ⁻¹ • u, j}` of `ρ ∘ σ` is the Hecke operator `T_{u,j}` of `ρ`. -/
theorem splitHeckeOperator_comp_galoisAction_apply (σ : E' ≃ₐ[E] E')
    {u : HeightOneSpectrum (𝓞 E')} (hu : u.conjPlace ≠ u)
    (hu' : (σ⁻¹ • u).conjPlace ≠ σ⁻¹ • u) {x : W} (hx : x ∈ ρ.splitSphericalVectors u hu)
    (j : ℕ) :
    splitHeckeOperator (ρ := ρ.comp (galoisAction E (Fin n) σ).toMonoidHom) (σ⁻¹ • u) hu' j x =
      ρ.splitHeckeOperator u hu j x := by
  have hcomp : (ρ.comp (galoisAction E (Fin n) σ).toMonoidHom).comp
      (ofSplitPlace E' (Fin n) (σ⁻¹ • u) hu') = (ρ.comp (ofSplitPlace E' (Fin n) u hu)).comp
        (GeneralLinearGroup.map (adicCompletionGaloisEquiv E σ u : _ →+* _)) :=
    MonoidHom.ext fun g ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [galoisAction_ofSplitPlace σ hu hu' g]
  have hsurj : Function.Surjective
      (GeneralLinearGroup.map (n := Fin n) (adicCompletionGaloisEquiv E σ u : _ →+* _)) := fun g ↦
    ⟨GeneralLinearGroup.map (adicCompletionGaloisEquiv E σ u).symm.toRingHom g,
      GeneralLinearGroup.ext fun i k ↦ by
        simp only [GeneralLinearGroup.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply]⟩
  -- `σ` restricts to an isomorphism of the local integers, so it keeps uniformizers.
  let ψ : (σ⁻¹ • u).adicCompletionIntegers E' ≃* u.adicCompletionIntegers E' :=
    { toFun := fun y ↦ ⟨adicCompletionGaloisEquiv E σ u (y : (σ⁻¹ • u).adicCompletion E'),
        (adicCompletionCongr_mem_adicCompletionIntegers_iff (valuation_algEquiv_apply σ u)).2
          y.property⟩
      invFun := fun y ↦ ⟨(adicCompletionGaloisEquiv E σ u).symm (y : u.adicCompletion E'), by
        rw [← adicCompletionCongr_mem_adicCompletionIntegers_iff (valuation_algEquiv_apply σ u),
          RingEquiv.apply_symm_apply]
        exact y.property⟩
      left_inv := fun y ↦ Subtype.ext ((adicCompletionGaloisEquiv E σ u).symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext ((adicCompletionGaloisEquiv E σ u).apply_symm_apply _)
      map_mul' := fun a b ↦ Subtype.ext
        (map_mul (adicCompletionGaloisEquiv E σ u) (a : (σ⁻¹ • u).adicCompletion E') (b : _)) }
  obtain ⟨ϖ, π, hϖ, hπ, heq⟩ :=
    exists_splitHeckeOperator_eq (ρ := ρ.comp (galoisAction E (Fin n) σ).toMonoidHom) hu'
  have hπ' : algebraMap (u.adicCompletionIntegers E') (u.adicCompletion E') (ψ ϖ) =
      (Units.map ((adicCompletionGaloisEquiv E σ u :
        (σ⁻¹ • u).adicCompletion E' →+* u.adicCompletion E') :
          (σ⁻¹ • u).adicCompletion E' →* u.adicCompletion E') π : (u.adicCompletion E')ˣ) := by
    rw [Units.coe_map, ← hπ]
    rfl
  rw [heq j, splitHeckeOperator_eq hu ρ ((MulEquiv.irreducible_iff ψ).2 hϖ) hπ' j, hcomp,
    integralGL_eq_comap_map_adicCompletionGaloisEquiv n σ u,
    doubleCosetOperator_comp_apply _ (fun g _ ↦ hsurj g) _
      ((mem_splitSphericalVectors_iff_mem_weightSpace hu).1 hx),
    map_minusculeDiag_ringEquiv]

/-- **Galois twists and split Hecke operators.** Let `t` turn the action of `g` into the action of
`σ g`. On a vector `x` with `t x` spherical at `u`, `t` carries the Hecke operator
`T_{σ⁻¹ • u, j}` to `T_{u,j}`. -/
theorem map_splitHeckeOperator_of_twist (σ : E' ≃ₐ[E] E') {t : W →ₗ[A] W}
    (ht : ∀ g y, t (ρ g y) = ρ (galoisAction E (Fin n) σ g) (t y))
    {u : HeightOneSpectrum (𝓞 E')} (hu : u.conjPlace ≠ u)
    (hu' : (σ⁻¹ • u).conjPlace ≠ σ⁻¹ • u) {x : W} (hx : t x ∈ ρ.splitSphericalVectors u hu)
    (j : ℕ) :
    t (ρ.splitHeckeOperator (σ⁻¹ • u) hu' j x) = ρ.splitHeckeOperator u hu j (t x) :=
  (map_splitHeckeOperator_apply hu' (ρ' := ρ.comp (galoisAction E (Fin n) σ).toMonoidHom) t
    (fun _ y ↦ ht _ y) j x).trans (splitHeckeOperator_comp_galoisAction_apply σ hu hu' hx j)

private theorem splitHeckeOperator_congr {u₁ u₂ : HeightOneSpectrum (𝓞 E')} (h : u₁ = u₂)
    (hu₁ : u₁.conjPlace ≠ u₁) (hu₂ : u₂.conjPlace ≠ u₂) (j : ℕ) :
    ρ.splitHeckeOperator u₁ hu₁ j = ρ.splitHeckeOperator u₂ hu₂ j := by
  subst h
  rfl

/-- **Galois twists and the places above `w`.** Let `σ` generate `Gal(E'/E)`, and let `t` turn the
action of `g` into that of `σ g` and preserve a subspace `M` of vectors spherical at every place
`u` above `w`. Let `B u` be the `j`-th Hecke operator at `u` on `M`. If `Θ u = Θ v` whenever
`t ∘ B u = B v ∘ t` on `M`, then `Θ` takes the same value at all places above `w`. -/
theorem eq_of_twist_splitHeckeOperator [Algebra.IsInvariant (𝓞 E) (𝓞 E') (E' ≃ₐ[E] E')]
    {σ : E' ≃ₐ[E] E'} (hσ : Submonoid.powers σ = ⊤) {t : W →ₗ[A] W}
    (ht : ∀ g y, t (ρ g y) = ρ (galoisAction E (Fin n) σ g) (t y)) {M : Submodule A W}
    (hM : ∀ x ∈ M, t x ∈ M) {w : HeightOneSpectrum (𝓞 E)}
    (h_split : ∀ u : {u : HeightOneSpectrum (𝓞 E') // u.under (𝓞 E) = w},
      u.val.conjPlace ≠ u.val)
    (h_sph : ∀ u : {u : HeightOneSpectrum (𝓞 E') // u.under (𝓞 E) = w},
      M ≤ ρ.splitSphericalVectors u.val (h_split u)) {j : ℕ}
    {B : {u : HeightOneSpectrum (𝓞 E') // u.under (𝓞 E) = w} → Module.End A M}
    (hB : ∀ u x, (B u x : W) = ρ.splitHeckeOperator u.val (h_split u) j x) {X : Type*}
    {Θ : {u : HeightOneSpectrum (𝓞 E') // u.under (𝓞 E) = w} → X}
    (hΘ : ∀ u v, t.restrict hM ∘ₗ B u = B v ∘ₗ t.restrict hM → Θ u = Θ v)
    (u v : {u : HeightOneSpectrum (𝓞 E') // u.under (𝓞 E) = w}) : Θ u = Θ v := by
  -- `t` carries the operator at `u` to the operator at `σ • u`.
  have step (u' : HeightOneSpectrum (𝓞 E')) (hu' : u'.under (𝓞 E) = w) :
      Θ ⟨u', hu'⟩ = Θ ⟨σ • u', by rw [under_smul, hu']⟩ := by
    refine hΘ _ _ (LinearMap.ext fun x ↦ Subtype.ext ?_)
    simp only [LinearMap.comp_apply, LinearMap.restrict_apply, hB]
    rw [splitHeckeOperator_congr (inv_smul_smul σ u').symm _
      (by rw [inv_smul_smul]; exact h_split ⟨u', hu'⟩)]
    exact map_splitHeckeOperator_of_twist σ ht (h_split ⟨σ • u', by rw [under_smul, hu']⟩) _
      (h_sph _ (hM x x.property)) j
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  -- `σ` generates the Galois group, which is transitive on the places above `w`.
  have key (u' : HeightOneSpectrum (𝓞 E')) (hu' : u'.under (𝓞 E) = v.under (𝓞 E)) :
      ∀ h : u'.under (𝓞 E) = w, Θ ⟨u', h⟩ = Θ ⟨v, hv⟩ :=
    induction_on_under (A := 𝓞 E) hσ (motive := fun u' ↦ ∀ h, Θ ⟨u', h⟩ = Θ ⟨v, hv⟩) u' hu'
      (fun _ ↦ rfl) fun u'' _ ih h ↦ by
        have h'' : u''.under (𝓞 E) = w := by rwa [under_smul] at h
        exact (step u'' h'').symm.trans (ih h'')
  exact key u (hu.trans hv.symm) hu

end Representation
