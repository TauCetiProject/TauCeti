/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Tau
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.NumberTheory.HeckeRing.GroupRing
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.DoubleCoset
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Commute
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic

/-!
# The Hecke elements at split places commute in the Hecke ring

Let `E` be a CM field, `K₀ ⊆ E` an imaginary quadratic field and `K(𝔑)` the principal level of an
ideal `𝔑` in the unitary similitudes. At a split place `w` with `𝔑 ⊄ w` and `𝔑 ⊄ conj w`, for
instance at a safe place, let `D_{w,j} = K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`, the double coset of
`TauCeti.heckeElement` for `η_j = diag(π 1_j, 1_{n - j})`. The basis elements of `D_{w,i}` and
`D_{u,j}` in the Hecke ring of the pair `(K(𝔑), GU⁺)` commute, for any two such places.

The basis element of `D_{w,j}` is the image of `τ_{w,j}` (`TauCeti.tauHecke`), so by the faithful
action of the Hecke ring on the coset `K(𝔑)` in the permutation representation on
`GL_n(𝔸_f) ⧸ K(𝔑)` it suffices that `τ_{w,i}` and `τ_{u,j}` act on it by commuting operators. There
`τ_{w,j}` acts as a central element times the split Hecke operator `T_{w,j}` of the restriction to
the unitary group of the representation twisted by the inverse transpose, and split Hecke operators
commute on spherical vectors. The inverse transpose enters through
`TauCeti.finiteAdelicUnitaryGroup.coe_dualOfSplitPlace`, and the representatives `γ_U` through
`HeckeRing.GLn.exists_forall_map_eq_and_residueKer_eq`.

## Main definitions

* `TauCeti.tauHeckeRing`: the element `τ_{w,j}` of the Hecke ring, for a chosen uniformizer.

## Main results

* `TauCeti.cosetFunctionHom_tauHecke`: the image of `τ_{w,j}` in the Hecke ring is the basis element
  of `D_{w,j}`.
* `TauCeti.commute_single_heckeElement`: the basis elements of `D_{w,i}` and `D_{u,j}` commute.
* `TauCeti.exists_tauHeckeRing_eq`: the element `τ_{w,j}` of the Hecke ring, for a chosen
  uniformizer, is the basis element of `D_{w,j}` for `j ≤ n` and `0` for `j > n`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.

## Attribution

Adapted from `New.Variety.asAlgebraHom_tauHecke_comm` in `src/Lib/Shimura/HeckeTower/Model.lean` of
the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the operators commute on fixed vectors of every representation; the statement in the Hecke
ring is new here.

`TauCeti.tauHeckeRing` corresponds to the elements `New.Variety.tauHecke` of the Hecke algebra used
in `New.Variety.OccursInWeight` (`grh/src/Lib/Shimura/Transfer/Lefschetz.lean` of
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix Module NumberField
  HeckeRing.GLn Representation TauCeti.finiteAdelicUnitaryGroup
open scoped HeckeCosetModule NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E] {n : ℕ} {𝔑 : Ideal (𝓞 E)}
  {S : Type*} [CommSemiring S]

section Action

variable {V : Type*} [AddCommMonoid V] [Module S V] (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V)

/-- The representation `g ↦ ρ((gᵀ)⁻¹)` of the unitary group, whose split Hecke operators are the
operators of `ρ` along the embeddings `j_w`. -/
private noncomputable def dualRestrict : Representation S (finiteAdelicUnitaryGroup E (Fin n)) V :=
  ρ.comp (GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
    (finiteAdelicUnitaryGroup E (Fin n)).subtype)

private theorem comp_dualOfSplitPlace {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) :
    ρ.comp ((finiteAdelicUnitaryGroup E (Fin n)).subtype.comp (dualOfSplitPlace E (Fin n) w hw)) =
      (dualRestrict ρ).comp (ofSplitPlace E (Fin n) w hw) :=
  MonoidHom.ext fun h ↦ congrArg ρ (coe_dualOfSplitPlace hw h)

variable {ρ} {v : V}

/-- A `K(𝔑)`-fixed vector is spherical for the dual restriction at `w`. -/
private theorem mem_splitSphericalVectors_dualRestrict {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1) :
    v ∈ (dualRestrict ρ).splitSphericalVectors w hw := by
  rw [mem_splitSphericalVectors_iff_mem_weightSpace, ← comp_dualOfSplitPlace]
  exact ρ.mem_weightSpace_comp_dualOfSplitPlace hw h𝔑 h𝔑' hv

variable (K₀) in
/-- On `K(𝔑)`-fixed vectors, `τ_{w,j}` acts as `ρ(c_w^{-j}) T_{w,j}`, for the split Hecke operator
`T_{w,j}` of the dual restriction. -/
private theorem asAlgebraHom_tauHecke_apply_eq_splitHeckeOperator {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)),
        finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j γ) v =
      ρ (centralScalar E K₀ (Fin n) w π ^ j)⁻¹ ((dualRestrict ρ).splitHeckeOperator w hw j v) := by
  rw [ρ.asAlgebraHom_tauHecke_apply hw h𝔑 h𝔑' hv hϖ hπ hj γ hγ, comp_dualOfSplitPlace,
    splitHeckeOperator_eq hw _ hϖ hπ]

/-- The operator of an element that commutes with the whole group commutes with the split Hecke
operators of the dual restriction. -/
private theorem apply_splitHeckeOperator_dualRestrict {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) {z : GL (Fin n) 𝔸ᶠ[E]} (hz : ∀ g, Commute z g) (j : ℕ) (x : V) :
    ρ z ((dualRestrict ρ).splitHeckeOperator w hw j x) =
      (dualRestrict ρ).splitHeckeOperator w hw j (ρ z x) := by
  exact map_splitHeckeOperator_apply hw (ρ z)
    (fun _ y ↦ LinearMap.congr_fun ((hz _).map ρ).eq y) j x

/-- The central factor `c_x^{-l}` of a Hecke element is central. -/
private theorem commute_centralScalar_pow_inv {x : HeightOneSpectrum (𝓞 E)}
    (σ : (x.adicCompletion E)ˣ) (l : ℕ) (g : GL (Fin n) 𝔸ᶠ[E]) :
    Commute (centralScalar E K₀ (Fin n) x σ ^ l)⁻¹ g :=
  ((commute_centralScalar x σ g).pow_left l).inv_left

variable (K₀) in
/-- On a `K(𝔑)`-fixed vector `v` whose image under `τ_{u,j}` is again `K(𝔑)`-fixed,
`τ_{w,i} τ_{u,j}` acts as `ρ(c_w^{-i}) ρ(c_u^{-j}) T_{w,i} T_{u,j}`. -/
private theorem asAlgebraHom_tauHecke_mul_apply {w u : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (hu : u.conjPlace ≠ u) (hw𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (hw𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) (hu𝔑 : ¬ 𝔑 ≤ u.asIdeal)
    (hu𝔑' : ¬ 𝔑 ≤ u.conjPlace.asIdeal) {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ)
    {π : (w.adicCompletion E)ˣ} (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    {ϖ' : u.adicCompletionIntegers E} (hϖ' : Irreducible ϖ') {π' : (u.adicCompletion E)ˣ}
    (hπ' : algebraMap _ (u.adicCompletion E) ϖ' = π') {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)),
        finrank (ResidueField (w.adicCompletionIntegers E)) U = i →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (γ' : Submodule (ResidueField (u.adicCompletionIntegers E))
      (Fin n → ResidueField (u.adicCompletionIntegers E)) → GL (Fin n) (u.adicCompletion E))
    (hγ' : ∀ U : Submodule (ResidueField (u.adicCompletionIntegers E))
      (Fin n → ResidueField (u.adicCompletionIntegers E)),
        finrank (ResidueField (u.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (u.adicCompletionIntegers E),
        A.map (algebraMap _ (u.adicCompletion E)) = γ' U ∧ A * B = ϖ' • 1 ∧ A.residueKer = U)
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    (hv' : ρ.asAlgebraHom (tauHecke K₀ hu S π' j γ') v ∈
      weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π i γ * tauHecke K₀ hu S π' j γ') v =
      ρ (centralScalar E K₀ (Fin n) w π ^ i)⁻¹ (ρ (centralScalar E K₀ (Fin n) u π' ^ j)⁻¹
        ((dualRestrict ρ).splitHeckeOperator w hw i
          ((dualRestrict ρ).splitHeckeOperator u hu j v))) := by
  rw [map_mul, mul_apply_eq_comp,
    asAlgebraHom_tauHecke_apply_eq_splitHeckeOperator K₀ hw hw𝔑 hw𝔑' hv' hϖ hπ hi γ hγ,
    asAlgebraHom_tauHecke_apply_eq_splitHeckeOperator K₀ hu hu𝔑 hu𝔑' hv hϖ' hπ' hj γ' hγ',
    ← apply_splitHeckeOperator_dualRestrict hw (commute_centralScalar_pow_inv (K₀ := K₀) π' j)]

end Action

/-! ### Commutation in the Hecke ring -/

section HeckeRing

variable [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]

section Tau

variable {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
  (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ)
  {π : (w.adicCompletion E)ˣ} (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
  (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
    (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
  (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
    (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
    ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
include h𝔑 h𝔑' hϖ hπ hγ

variable (K₀ S) in
/-- `τ_{w,j}` represents an element of the Hecke ring of the pair `(K(𝔑), GU⁺)`. -/
theorem tauHecke_mem_heckeRepresentatives :
    tauHecke K₀ hw S π j γ ∈ (unitarySimilitudesPlus E (Fin n)).heckeRepresentatives
      (similitudePrincipalLevel E (Fin n) 𝔑) S :=
  Submonoid.mem_heckeRepresentatives.2 ⟨tauHecke_mem_universalLevelAlgebra hw h𝔑 h𝔑' π hϖ γ hγ,
    MonoidAlgebra.mem_supported.1 (tauHecke_mem_supported_unitarySimilitudesPlus hw hπ γ hγ)⟩

variable (K₀ S) in
/-- **The image of `τ_{w,j}` in the Hecke ring** is the basis element of the double coset
`K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`. -/
theorem cosetFunctionHom_tauHecke (hj : j ≤ n) :
    Submonoid.cosetFunctionHom (unitarySimilitudesPlus E (Fin n))
        (similitudePrincipalLevel E (Fin n) 𝔑) S
        ⟨tauHecke K₀ hw S π j γ, tauHecke_mem_heckeRepresentatives K₀ S hw h𝔑 h𝔑' hϖ hπ γ hγ⟩ =
      HeckeCosetModule.single S (HeckeCoset.mk _ _ ⟨heckeElement K₀ hw π j (minusculeDiag π n j),
        heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hπ n j⟩) 1 := by
  classical
  refine HeckeCosetModule.ext fun D ↦ ?_
  induction D using HeckeCoset.induction with | _ g
  rw [Submonoid.cosetFunctionHom_apply_mk, HeckeCosetModule.single_apply,
    coe_mapDomain_coeff_tauHecke K₀ hw S h𝔑 h𝔑' hϖ hπ hj γ hγ, Set.indicator_apply,
    Subgroup.mk_mem_image_iff_of_forall_mul_mem (W := similitudePrincipalLevel E (Fin n) 𝔑)
      fun _ hx _ hk ↦ DoubleCoset.mul_mem_doubleCoset_of_mem_right hx hk,
    ← HeckeCoset.toSet_mk (Δ := unitarySimilitudesPlus E (Fin n))
      ⟨_, heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hπ n j⟩,
    HeckeCoset.mem_toSet_iff, Pi.one_apply]
  exact if_congr eq_comm rfl rfl

end Tau

variable (K₀ S) in
/-- **The Hecke elements at split places commute.** Let `w` and `u` be split places such that `𝔑`
is contained in none of `w`, `conj w`, `u` and `conj u`, with uniformizers of images `π` and `π'`,
and `i, j ≤ n`. In the Hecke ring of the pair `(K(𝔑), GU⁺)` the basis elements of
`K(𝔑) c_w^{-i} j_w(η_iᵀ) K(𝔑)` and `K(𝔑) c_u^{-j} j_u(η_jᵀ) K(𝔑)` commute. -/
theorem commute_single_heckeElement {w u : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hu : u.conjPlace ≠ u) (hw𝔑 : ¬ 𝔑 ≤ w.asIdeal) (hw𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    (hu𝔑 : ¬ 𝔑 ≤ u.asIdeal) (hu𝔑' : ¬ 𝔑 ≤ u.conjPlace.asIdeal)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {ϖ' : u.adicCompletionIntegers E}
    (hϖ' : Irreducible ϖ') {π' : (u.adicCompletion E)ˣ}
    (hπ' : algebraMap _ (u.adicCompletion E) ϖ' = π') {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Commute
      (HeckeCosetModule.single S (HeckeCoset.mk (similitudePrincipalLevel E (Fin n) 𝔑)
        (similitudePrincipalLevel E (Fin n) 𝔑) ⟨heckeElement K₀ hw π i (minusculeDiag π n i),
          heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hπ n i⟩) 1)
      (HeckeCosetModule.single S (HeckeCoset.mk (similitudePrincipalLevel E (Fin n) 𝔑)
        (similitudePrincipalLevel E (Fin n) 𝔑) ⟨heckeElement K₀ hu π' j (minusculeDiag π' n j),
          heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hu hπ' n j⟩) 1) := by
  obtain ⟨γ, hγ⟩ := exists_forall_map_eq_and_residueKer_eq hϖ
    (IsFractionRing.injective _ (w.adicCompletion E)) n
  obtain ⟨γ', hγ'⟩ := exists_forall_map_eq_and_residueKer_eq hϖ'
    (IsFractionRing.injective _ (u.adicCompletion E)) n
  rw [← cosetFunctionHom_tauHecke K₀ S hw hw𝔑 hw𝔑' hϖ hπ γ (fun U _ ↦ hγ U) hi,
    ← cosetFunctionHom_tauHecke K₀ S hu hu𝔑 hu𝔑' hϖ' hπ' γ' (fun U _ ↦ hγ' U) hj, commute_iff_eq,
    ← map_mul, ← map_mul, Submonoid.cosetFunctionHom_eq_cosetFunctionHom_iff]
  -- compare the two products on the coset `K(𝔑)` in the permutation representation
  let ρ := ofMulAction S (GL (Fin n) 𝔸ᶠ[E])
    (GL (Fin n) 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E (Fin n) 𝔑)
  have hv := Representation.single_one_mem_weightSpace_ofMulAction S
    (similitudePrincipalLevel E (Fin n) 𝔑)
  set v := MonoidAlgebra.single
    ((1 : GL (Fin n) 𝔸ᶠ[E]) : GL (Fin n) 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E (Fin n) 𝔑) (1 : S)
  have h_mem {a : MonoidAlgebra S (GL (Fin n) 𝔸ᶠ[E])}
      (ha : a ∈ (unitarySimilitudesPlus E (Fin n)).heckeRepresentatives
        (similitudePrincipalLevel E (Fin n) 𝔑) S) : ρ.asAlgebraHom a v ∈
      weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1 :=
    Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff.1 (Submonoid.mem_heckeRepresentatives.1 ha).1
  -- apply `τ_{w,i} τ_{u,j}` and `τ_{u,j} τ_{w,i}` to the coset `K(𝔑)`; split Hecke operators
  -- commute on spherical vectors, and so do the central factors
  have key : ρ.asAlgebraHom (tauHecke K₀ hw S π i γ * tauHecke K₀ hu S π' j γ') v =
      ρ.asAlgebraHom (tauHecke K₀ hu S π' j γ' * tauHecke K₀ hw S π i γ) v := by
    rw [asAlgebraHom_tauHecke_mul_apply K₀ hw hu hw𝔑 hw𝔑' hu𝔑 hu𝔑' hϖ hπ hϖ' hπ' hi hj γ
        (fun U _ ↦ hγ U) γ' (fun U _ ↦ hγ' U) hv
        (h_mem (tauHecke_mem_heckeRepresentatives K₀ S hu hu𝔑 hu𝔑' hϖ' hπ' γ' fun U _ ↦ hγ' U)),
      asAlgebraHom_tauHecke_mul_apply K₀ hu hw hu𝔑 hu𝔑' hw𝔑 hw𝔑' hϖ' hπ' hϖ hπ hj hi γ'
        (fun U _ ↦ hγ' U) γ (fun U _ ↦ hγ U) hv
        (h_mem (tauHecke_mem_heckeRepresentatives K₀ S hw hw𝔑 hw𝔑' hϖ hπ γ fun U _ ↦ hγ U)),
      splitHeckeOperator_apply_splitHeckeOperator_apply_comm hw hu
        (mem_splitSphericalVectors_dualRestrict hw hw𝔑 hw𝔑' hv)]
    exact LinearMap.congr_fun ((commute_centralScalar_pow_inv (K₀ := K₀) π i _).map ρ).eq _
  refine Finsupp.ext fun q ↦ ?_
  have h := congrArg (fun a ↦ a.coeff q) key
  simpa only [ρ, v, MulMemClass.coe_mul, MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single_one]
    using h

section Chosen

variable (K₀ 𝔑 S) in
/-- The element **`τ_{w,j}` of the Hecke ring** of the pair `(K(𝔑), GU⁺)` at a split place `w`,
for a uniformizer `ϖ` of `𝒪_w` chosen once and for all: the basis element of the double coset
`K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`, `η_j = diag(ϖ 1_j, 1_{n - j})`, for `j ≤ n`, and `0` for `j > n`.
When `𝔑 ⊄ w` and `𝔑 ⊄ conj w` it is the image of the element `τ_{w,j}` of the group ring
(`TauCeti.cosetFunctionHom_tauHecke`). -/
noncomputable def tauHeckeRing (n : ℕ) {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (j : ℕ) :
    𝕋 (unitarySimilitudesPlus E (Fin n)) (similitudePrincipalLevel E (Fin n) 𝔑) S :=
  let ϖ := Classical.choose (IsDiscreteValuationRing.exists_irreducible
    (w.adicCompletionIntegers E))
  let π : (w.adicCompletion E)ˣ := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ (w.adicCompletion E))).2
      (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible
        (w.adicCompletionIntegers E))).ne_zero)
  if j ≤ n then
    HeckeCosetModule.single S (HeckeCoset.mk _ _ ⟨heckeElement K₀ hw π j (minusculeDiag π n j),
      heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw (ϖ := ϖ) rfl n j⟩) 1
  else 0

variable (K₀ 𝔑 S) in
/-- **The chosen uniformizer of `τ_{w,j}`**: for some uniformizer `ϖ` of `𝒪_w`, with image `π`,
`τ_{w,j}` in the Hecke ring is the basis element of `K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)` for `j ≤ n` and
`0` for `j > n`. -/
theorem exists_tauHeckeRing_eq (n : ℕ) {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (j : ℕ) :
    ∃ (ϖ : w.adicCompletionIntegers E) (_ : Irreducible ϖ) (π : (w.adicCompletion E)ˣ)
      (hπ : algebraMap _ (w.adicCompletion E) ϖ = π),
      tauHeckeRing K₀ 𝔑 S n hw j = if j ≤ n then
        HeckeCosetModule.single S (HeckeCoset.mk _ _ ⟨heckeElement K₀ hw π j (minusculeDiag π n j),
          heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hπ n j⟩) 1
      else 0 :=
  ⟨_, Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible
    (w.adicCompletionIntegers E)), _, rfl, rfl⟩

end Chosen

end HeckeRing

end TauCeti
