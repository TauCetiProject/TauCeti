/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.AdicCompletion
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.Algebra.Group.Semiconj
import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Hecke operators of the finite adelic unitary group at a split place

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`), `K₀ = G_f ∩ GL_n(Ô)` its standard compact open subgroup and
`w` a finite place that is **split**, `conj w ≠ w`. The embedding
`ι_w : GL_n(E_w) → G_f` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) has component `g` at `w`,
the inverse transpose of the conjugate of `g` at `conj w` and `1` elsewhere. This file defines the
spherical Hecke operators of a representation of `G_f` at `w`.

* The subgroup `K_w = ι_w(GL_n(𝒪_w))` of `G_f` is the set of elements of `K₀` whose components
  away from `w` and `conj w` are `1` (`TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup_eq`); in
  particular it is the same for `w` and `conj w`, and it is compact.
* A vector of a representation `ρ` of `G_f` is **spherical at `w`** if `K_w` fixes it
  (`Representation.splitSphericalVectors`). Every vector fixed by the elements of `K₀` that are
  trivial at a set of places `S` is spherical at each split `w` with `w, conj w ∉ S`.
* For `0 ≤ j ≤ n` the **Hecke operator** `T_{w,j}` (`Representation.splitHeckeOperator`) is the
  double coset operator (`Representation.doubleCosetOperator`) of
  `GL_n(𝒪_w) diag(ϖ_w 1_j, 1_{n-j}) GL_n(𝒪_w)` for the representation `ρ ∘ ι_w` of `GL_n(E_w)`,
  for a uniformizer `ϖ_w` of `E_w`. The double coset does not depend on the uniformizer
  (`HeckeRing.GLn.doubleCoset_minusculeDiag_eq`), so neither does `T_{w,j}`
  (`Representation.splitHeckeOperator_eq`).

On spherical vectors `T_{w,j}` is the finite sum of the translates `ρ(ι_w(q η_j))` over the
representatives `q` of `GL_n(𝒪_w) ⧸ (GL_n(𝒪_w) ∩ η_j GL_n(𝒪_w) η_j⁻¹)`
(`Representation.splitHeckeOperator_apply_eq_finsum`), it maps spherical vectors to spherical
vectors, and `T_{w,0}` is the identity on them. Linear maps intertwining the actions of `ι_w`
intertwine the operators; in particular every element of `G_f` trivial at `w` and `conj w`
commutes with `T_{w,j}`. On vectors spherical at `w`, so does every element of `G_f` whose
component at `w` lies in `GL_n(𝒪_w)`, and hence `T_{w,j}` preserves the vectors spherical at `w` on
which a subgroup integral at `w` and `conj w` acts through a character.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup E ι w hw`: the subgroup `K_w` of `G_f`.
* `Representation.splitSphericalVectors ρ w hw`: the vectors spherical at `w`.
* `Representation.splitHeckeOperator ρ w hw j`: the Hecke operator `T_{w,j}`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup_eq`: `K_w` is `K₀` intersected with the
  elements supported on `{w, conj w}`.
* `TauCeti.finiteAdelicUnitaryGroup.mem_sphericalSubgroup_of_mem_supportedOn`: an element supported
  on `{w, conj w}` and integral at `w` lies in `K_w`.
* `TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_mem_sphericalSubgroup_iff`: the dual
  embedding `j_w = ι_w ∘ θ` also carries exactly `GL_n(𝒪_w)` into `K_w`.
* `Representation.weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le_of_apply_eq_one`,
  `Representation.weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le`: vectors of a
  level containing `K_w`, with a character trivial on `K_w`, are spherical at `w`.
* `Representation.linearCharacter_ofSplitPlace_scalar_eq_one`: a character by which `G_f` acts on a
  nonzero vector fixed by `K_w` is trivial on the unit scalars `ι_w(ξ)`.
* `Representation.splitHeckeOperator_eq`, `Representation.exists_splitHeckeOperator_eq`:
  `T_{w,j}` for any uniformizer and existence of a realizing uniformizer.
* `Representation.splitHeckeOperator_of_le`: `T_{w,j} = T_{w,n}` for `n ≤ j`.
* `Representation.splitHeckeOperator_apply_mem_splitSphericalVectors`,
  `Representation.splitHeckeOperator_zero_apply`,
  `Representation.splitHeckeOperator_apply_eq_finsum`,
  `Representation.splitHeckeOperator_apply_eq_finsum_of_isCosetSystem`: `T_{w,j}` on spherical
  vectors.
* `Representation.apply_splitHeckeOperator_mem_of_forall_apply_mem`: an additive map whose values
  on the translates `ρ(ι_w(x)) v` lie in an additive submonoid takes its value at `T_{w,j} v` there.
* `HeckeRing.GLn.natCard_quotient_conjAct_minusculeDiag`: for `j ≤ n` that sum has `[n, j]_q`
  terms.
* `Representation.apply_ofSplitPlace_comm`, `Representation.map_splitHeckeOperator_apply`,
  `Representation.map_splitHeckeOperator_apply_semilinear`,
  `Representation.splitHeckeOperator_apply_comm`: intertwiners and commutation.
* `Representation.splitHeckeOperator_apply_comm_of_proj_mem`,
  `Representation.splitHeckeOperator_apply_mem_weightSpace`: commutation with elements integral at
  `w` and preservation of level spaces, on vectors spherical at `w`.
* `Representation.splitHeckeOperator_apply_mem`: `T_{w,j}` keeps every submodule kept by the
  translations by `ι_w(GL_n(E_w))`.
* `Representation.splitHeckeOperatorRestrict`: `T_{w,j}` on the vectors of a level `K` that
  contains `K_w` and is integral at `w` and `conj w`.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93.
* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.

## Attribution

The subgroup `K_w`, spherical vectors and the operators `T_{w,j}` follow `New.maxCompactAt`,
`New.sphericalAt`, `New.heckeGL` and `New.heckeSplit` (with `New.mem_sphericalAt_iff`,
`New.levelSpace_le_sphericalAt`, `New.map_heckeSplit` and `New.heckeSplit_comm_of_trivialOn`) in
the files `src/Lib/Adelic/Unitary/Defs.lean` and `src/Lib/Weil/Unramified/SplitHecke.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
[ShortProof]. `Representation.splitHeckeOperator_apply_comm_of_proj_mem` and
`Representation.splitHeckeOperator_apply_mem_weightSpace` are ported from
`New.heckeSplit_comm_of_atPlace_mem` and `New.heckeSplit_mem_levelSpace` in
`src/Lib/Weil/Unramified/SplitHecke.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from grh-lean). There the double coset is described by valuations of entries and of the
determinant; here it is the double coset of the diagonal matrix `η_j`, shown to be independent of
the uniformizer.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise

/-! ### The subgroup `K_w` at a split place -/

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

variable (E ι) in
/-- The subgroup `K_w = ι_w(GL_n(𝒪_w))` of `G_f` at a split place `w`: by `sphericalSubgroup_eq`,
the elements of `K₀` whose components away from `w` and `conj w` are `1`. -/
def sphericalSubgroup (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι).map (ofSplitPlace E ι w hw)

/-- `ι_w(k)` lies in `K_w` exactly when `k ∈ GL_n(𝒪_w)`. -/
@[simp]
theorem ofSplitPlace_mem_sphericalSubgroup_iff {k : GL ι (w.adicCompletion E)} :
    ofSplitPlace E ι w hw k ∈ sphericalSubgroup E ι w hw ↔
      k ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι :=
  Subgroup.mem_map_iff_mem (ofSplitPlace_injective hw)

/-- `j_w(h)` lies in `K_w` exactly when `h ∈ GL_n(𝒪_w)`, for the dual embedding
`j_w = ι_w ∘ θ` (`dualOfSplitPlace`). -/
@[simp]
theorem dualOfSplitPlace_mem_sphericalSubgroup_iff {h : GL ι (w.adicCompletion E)} :
    dualOfSplitPlace E ι w hw h ∈ sphericalSubgroup E ι w hw ↔
      h ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι := by
  rw [dualOfSplitPlace_apply, ofSplitPlace_mem_sphericalSubgroup_iff,
    inverseTranspose_mem_integralGL_iff]

/-- An element supported on `{w, conj w}` whose component at `w` is integral lies in `K_w`. -/
theorem mem_sphericalSubgroup_of_mem_supportedOn {g : finiteAdelicUnitaryGroup E ι}
    (hs : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))))
    (hg : proj E ι w g ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι) :
    g ∈ sphericalSubgroup E ι w hw := by
  obtain ⟨k, rfl⟩ : g ∈ (ofSplitPlace E ι w hw).range := by
    rwa [range_ofSplitPlace_eq_supportedOn hw]
  exact (ofSplitPlace_mem_sphericalSubgroup_iff hw).mpr (by rwa [proj_ofSplitPlace_self] at hg)

/-- **`K_w` is `K₀` intersected with the elements supported on `{w, conj w}`.** -/
theorem sphericalSubgroup_eq :
    sphericalSubgroup E ι w hw =
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace} := by
  ext g
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2 hk,
      ofSplitPlace_mem_supportedOn hw k⟩
  · rintro ⟨hK, hS⟩
    exact mem_sphericalSubgroup_of_mem_supportedOn hw hS
      (mem_integralAdelicUnitaryGroup_iff_forall_place.mp hK w)

/-- `K_w ⊆ K₀`. -/
theorem sphericalSubgroup_le_integralAdelicUnitaryGroup :
    sphericalSubgroup E ι w hw ≤ integralAdelicUnitaryGroup E ι :=
  (sphericalSubgroup_eq hw).trans_le inf_le_left

/-- `K_w` is the same subgroup for `w` and for `conj w`. -/
theorem sphericalSubgroup_conjPlace (hw' : w.conjPlace.conjPlace ≠ w.conjPlace) :
    sphericalSubgroup E ι w.conjPlace hw' = sphericalSubgroup E ι w hw := by
  rw [sphericalSubgroup_eq, sphericalSubgroup_eq, conjPlace_conjPlace, Set.pair_comm]

/-- `K_w` is compact. -/
theorem isCompact_sphericalSubgroup :
    IsCompact (sphericalSubgroup E ι w hw : Set (finiteAdelicUnitaryGroup E ι)) := by
  rw [sphericalSubgroup, Subgroup.coe_map]
  exact (isCompact_range (Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring
    (K := w.adicCompletion E) ι).continuous).image (continuous_ofSplitPlace hw)

end TauCeti.finiteAdelicUnitaryGroup

namespace HeckeRing.GLn

variable {E : Type*} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)}

/-- **The number of single cosets in `K η_j K` at a place `w`**, with `K = GL_n(𝒪_w)` and
`η_j = diag(π 1_j, 1_{n-j})` for a uniformizer `π` of `E_w`: for `j ≤ n` it is the Gaussian
binomial `[n, j]_q` with `q = Nat.card (𝓞 E ⧸ w.asIdeal)`. These cosets index the sums of
`Representation.splitHeckeOperator_apply_eq_finsum`. -/
theorem natCard_quotient_conjAct_minusculeDiag {n : ℕ} {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n) :
    Nat.card (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) ⧸
      (ConjAct.toConjAct (minusculeDiag π n j) •
        integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).subgroupOf
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))) =
      gaussianBinomial (Nat.card (𝓞 E ⧸ w.asIdeal)) n j := by
  have hres : Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) =
      Nat.card (𝓞 E ⧸ w.asIdeal) :=
    Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv
  have hdeg := degree_minusculeCoset (n := n) hϖ hπ hj
  rw [minusculeCoset_def, HeckeCoset.degree_mk, hres] at hdeg
  -- `Subgroup.relIndex H K` is defined as `(H.subgroupOf K).index`, a `Nat.card`
  exact (Subgroup.index_eq_card _).symm.trans hdeg

end HeckeRing.GLn

/-! ### Spherical vectors and Hecke operators -/

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]

variable (ρ : Representation A (finiteAdelicUnitaryGroup E ι) W)

variable (w) in
/-- The vectors of a representation `ρ` of `G_f` **spherical at a split place `w`**: those fixed
by the subgroup `K_w = ι_w(GL_n(𝒪_w))` (`TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup`). -/
def splitSphericalVectors : Submodule A W :=
  weightSpace (ρ.comp (sphericalSubgroup E ι w hw).subtype) 1

variable {ρ} {v : W}

/-- A vector is spherical at `w` exactly when every element of `K_w` fixes it. -/
@[simp]
theorem mem_splitSphericalVectors_iff :
    v ∈ ρ.splitSphericalVectors w hw ↔ ∀ g ∈ sphericalSubgroup E ι w hw, ρ g v = v := by
  simp [splitSphericalVectors, mem_weightSpace]

/-- A vector is spherical at `w` exactly when `GL_n(𝒪_w)` fixes it through `ι_w`. -/
theorem mem_splitSphericalVectors_iff_mem_weightSpace :
    v ∈ ρ.splitSphericalVectors w hw ↔
      v ∈ weightSpace ((ρ.comp (ofSplitPlace E ι w hw)).comp
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι).subtype) 1 := by
  rw [mem_splitSphericalVectors_iff, mem_weightSpace]
  constructor
  · intro h k
    simpa using h _ ((ofSplitPlace_mem_sphericalSubgroup_iff hw).2 k.property)
  · rintro h g hg
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
    simpa using h ⟨k, hk⟩

/-- Being spherical at `w` and at `conj w` are the same. -/
theorem splitSphericalVectors_conjPlace (hw' : w.conjPlace.conjPlace ≠ w.conjPlace) :
    ρ.splitSphericalVectors w.conjPlace hw' = ρ.splitSphericalVectors w hw := by
  ext v
  rw [mem_splitSphericalVectors_iff, mem_splitSphericalVectors_iff,
    sphericalSubgroup_conjPlace hw hw']

/-- **Vectors of a level with a character are spherical.** If `K` contains `K_w` and the
character `χ` of `K` is trivial on `K_w`, the vectors on which `K` acts through `χ` are spherical
at `w`. -/
theorem weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le_of_apply_eq_one
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : sphericalSubgroup E ι w hw ≤ K)
    {χ : K →* A}
    (hχ : ∀ k : K, (k : finiteAdelicUnitaryGroup E ι) ∈ sphericalSubgroup E ι w hw → χ k = 1) :
    weightSpace (ρ.comp K.subtype) χ ≤ ρ.splitSphericalVectors w hw := fun _ hv ↦
  (mem_splitSphericalVectors_iff hw).2 fun g hg ↦ by
    simpa [hχ ⟨g, hK hg⟩ hg] using mem_weightSpace.1 hv ⟨g, hK hg⟩

/-- **Vectors of a level containing `K_w` are spherical at `w`.** -/
theorem weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : sphericalSubgroup E ι w hw ≤ K) :
    weightSpace (ρ.comp K.subtype) 1 ≤ ρ.splitSphericalVectors w hw :=
  weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le_of_apply_eq_one hw hK
    fun k _ ↦ _root_.one_apply k

/-- **Level spaces are spherical away from their places.** A vector fixed by the elements of `K₀`
that are trivial at a set `S` of places is spherical at every split place `w` with `w ∉ S` and
`conj w ∉ S`. -/
theorem weightSpace_le_splitSphericalVectors {S : Set (HeightOneSpectrum (𝓞 E))} (hS : w ∉ S)
    (hS' : w.conjPlace ∉ S) :
    weightSpace (ρ.comp (integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι Sᶜ).subtype) 1 ≤
      ρ.splitSphericalVectors w hw :=
  weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le hw <|
    (sphericalSubgroup_eq hw).trans_le <| inf_le_inf_left _ <|
      supportedOn_mono (by simp [Set.insert_subset_iff, hS, hS'])

/-- Elements of `G_f` trivial at `w` and `w.conjPlace` commute with the action of
`ofSplitPlace E ι w hw x`. -/
theorem apply_ofSplitPlace_comm {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (x : GL ι (w.adicCompletion E)) (y : W) :
    ρ g (ρ (ofSplitPlace E ι w hw x) y) = ρ (ofSplitPlace E ι w hw x) (ρ g y) :=
  ((commute_ofSplitPlace hw hg x).map ρ).apply_apply y

/-- A `σ`-semilinear map intertwining `ρ ∘ ι_w` and `ρ' ∘ ι_w` preserves vectors spherical at
`w`. -/
theorem map_mem_splitSphericalVectors_semilinear {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E ι) W'} {σ : A →+* A} (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL ι (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E ι w hw x) y) = ρ' (ofSplitPlace E ι w hw x) (L y))
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    L v ∈ ρ'.splitSphericalVectors w hw := by
  rw [mem_splitSphericalVectors_iff_mem_weightSpace, mem_weightSpace] at hv ⊢
  intro k
  simpa [MonoidHom.comp_apply] using (hL k.val v).symm.trans (congrArg L (hv k))

/-- A linear map intertwining `ρ ∘ ι_w` and `ρ' ∘ ι_w` preserves vectors spherical at `w`. -/
theorem map_mem_splitSphericalVectors {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E ι) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL ι (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E ι w hw x) y) = ρ' (ofSplitPlace E ι w hw x) (L y))
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    L v ∈ ρ'.splitSphericalVectors w hw :=
  map_mem_splitSphericalVectors_semilinear hw L hL hv

/-- Elements of `G_f` trivial at `w` and `w.conjPlace` preserve vectors spherical at `w`. -/
theorem apply_mem_splitSphericalVectors {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ g v ∈ ρ.splitSphericalVectors w hw :=
  map_mem_splitSphericalVectors hw (ρ g) (apply_ofSplitPlace_comm hw hg) hv

/-! ### The Hecke operators `T_{w,j}` -/

variable {n : ℕ} (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)

private def splitHeckeUniformizer (w : HeightOneSpectrum (𝓞 E)) : (w.adicCompletion E)ˣ :=
  (IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (w.adicCompletionIntegers E) (w.adicCompletion E)).choose_spec.choose

variable (w) in
/-- The **Hecke operator `T_{w,j}`** of a representation `ρ` of `G_f` at a split place `w`: the
double coset operator of `GL_n(𝒪_w) diag(ϖ_w 1_j, 1_{n-j}) GL_n(𝒪_w)` for the representation
`ρ ∘ ι_w` of `GL_n(E_w)`, at a chosen uniformizer `ϖ_w` of `E_w`. It does not depend on the
choice (`Representation.splitHeckeOperator_eq`). The operators of interest are those with
`0 ≤ j ≤ n`; for `j ≥ n` the diagonal matrix is the scalar `ϖ_w`. -/
def splitHeckeOperator (j : ℕ) : Module.End A W :=
  doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
    (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
    (minusculeDiag (splitHeckeUniformizer w) n j)

/-- **`T_{w,j}` for any uniformizer.** For an irreducible `ϖ` of `𝒪_w` with image `π` in `E_w`,
`T_{w,j}` is the double coset operator of `η_j = diag(π 1_j, 1_{n-j})`. -/
theorem splitHeckeOperator_eq {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (j : ℕ) :
    ρ.splitHeckeOperator w hw j =
      doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
        (minusculeDiag π n j) := by
  have h₀ := (IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (w.adicCompletionIntegers E) (w.adicCompletion E)).choose_spec.choose_spec
  rw [splitHeckeOperator, splitHeckeUniformizer, doubleCosetOperator_def, doubleCosetOperator_def,
    doubleCoset_minusculeDiag_eq h₀.1 h₀.2 hϖ hπ]

/-- Existence of a uniformizer `ϖ` of `𝒪_w` with image `π` in `E_w` realizing every
`ρ.splitHeckeOperator w hw j` as the double coset operator of `minusculeDiag π n j` (whose first
`min j n` diagonal entries are `π` and the remaining entries are `1`, so it is the scalar `π`
for `j ≥ n`). -/
theorem exists_splitHeckeOperator_eq :
    ∃ (ϖ : w.adicCompletionIntegers E) (π : (w.adicCompletion E)ˣ),
      Irreducible ϖ ∧ algebraMap _ (w.adicCompletion E) ϖ = π ∧
      ∀ j : ℕ, ρ.splitHeckeOperator w hw j =
        doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
          (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
          (minusculeDiag π n j) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
      (w.adicCompletionIntegers E) (w.adicCompletion E)
  exact ⟨ϖ, π, hϖ, hπ, fun j ↦ splitHeckeOperator_eq hw ρ hϖ hπ j⟩

/-- For `n ≤ j`, `T_{w,j} = T_{w,n}`: both are the double coset operator of the scalar matrix
`ϖ_w`. -/
theorem splitHeckeOperator_of_le {j : ℕ} (hj : n ≤ j) :
    ρ.splitHeckeOperator w hw j = ρ.splitHeckeOperator w hw n := by
  obtain ⟨-, π, -, -, h⟩ := exists_splitHeckeOperator_eq hw ρ
  rw [h, h, minusculeDiag_of_le π hj, minusculeDiag_of_le π le_rfl]

variable {ρ}

/-- **`T_{w,j}` preserves the vectors spherical at `w`.** -/
theorem splitHeckeOperator_apply_mem_splitSphericalVectors (hv : v ∈ ρ.splitSphericalVectors w hw)
    (j : ℕ) : ρ.splitHeckeOperator w hw j v ∈ ρ.splitSphericalVectors w hw := by
  obtain ⟨_, _, _, _, heq⟩ := ρ.exists_splitHeckeOperator_eq hw
  rw [mem_splitSphericalVectors_iff_mem_weightSpace] at hv ⊢
  rw [heq]
  exact doubleCosetOperator_apply_mem_weightSpace _ hv

/-- On spherical vectors, `T_{w,j}` is the sum of translates over any system of left coset
representatives for `GL_n(𝒪_w) η_j GL_n(𝒪_w)`, where `η_j = diag(π 1_j, 1_{n-j})` and `π` is
the image of the uniformizer `ϖ`. -/
theorem splitHeckeOperator_apply_eq_finsum_of_isCosetSystem {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} {β : Type*}
    {reps : β → GL (Fin n) (w.adicCompletion E)}
    (h : Subgroup.IsCosetSystem
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (minusculeDiag π n j) reps)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw j v = ∑ᶠ i, ρ (ofSplitPlace E (Fin n) w hw (reps i)) v := by
  rw [splitHeckeOperator_eq hw ρ hϖ hπ]
  simpa only [MonoidHom.comp_apply] using
    doubleCosetOperator_apply_eq_finsum_of_isCosetSystem h
      ((mem_splitSphericalVectors_iff_mem_weightSpace hw).mp hv)

/-- **`T_{w,j}` on spherical vectors.** For a uniformizer `π` of `E_w` and
`K = GL_n(𝒪_w)`, `T_{w,j} v` is the sum of the translates `ρ(ι_w(q η_j)) v` over representatives
`q` of `K ⧸ (K ∩ η_j K η_j⁻¹)`, where `η_j = diag(π 1_j, 1_{n-j})`. -/
theorem splitHeckeOperator_apply_eq_finsum {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (j : ℕ)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw j v =
      ∑ᶠ q : integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) ⧸
          (ConjAct.toConjAct (minusculeDiag π n j) •
            integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).subgroupOf
            (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)),
        ρ (ofSplitPlace E (Fin n) w hw ((q.out : GL (Fin n) (w.adicCompletion E)) *
          minusculeDiag π n j)) v :=
  splitHeckeOperator_apply_eq_finsum_of_isCosetSystem hw hϖ hπ
    (Subgroup.isCosetSystem_out_mul _ _ _) hv

/-- **`T_{w,j}` preserves values on the local orbit.** Let `l : W →+ M` be additive with
`l (ρ(ι_w(x)) v) ∈ s` for every `x ∈ GL_n(E_w)`, where `s` is an additive submonoid of `M`. Then
`l (T_{w,j} v) ∈ s`: the operator `T_{w,j}` is a sum of translates `ρ(ι_w(x))`, or `0`. -/
theorem apply_splitHeckeOperator_mem_of_forall_apply_mem {M S : Type*} [AddCommMonoid M]
    [SetLike S M] [AddSubmonoidClass S M] {s : S} (l : W →+ M)
    (hs : ∀ x : GL (Fin n) (w.adicCompletion E), l (ρ (ofSplitPlace E (Fin n) w hw x) v) ∈ s)
    (j : ℕ) : l (ρ.splitHeckeOperator w hw j v) ∈ s := by
  obtain ⟨-, π, -, -, h⟩ := ρ.exists_splitHeckeOperator_eq hw
  rw [h, doubleCosetOperator_def, heckeOperator_def]
  refine finsum_induction (fun T : Module.End A W ↦ l (T v) ∈ s) (by simp [zero_mem])
    (fun T₁ T₂ h₁ h₂ ↦ by simpa using add_mem h₁ h₂) fun q ↦ ?_
  by_cases hq : (q.out : GL (Fin n) (w.adicCompletion E)) ∈ DoubleCoset.doubleCoset
    (minusculeDiag π n j) (integralGL (w.adicCompletionIntegers E)
      (w.adicCompletion E) (Fin n)) (integralGL (w.adicCompletionIntegers E)
      (w.adicCompletion E) (Fin n))
  · rw [LinearMap.smul_apply, Set.indicator_of_mem hq, Pi.one_apply, one_smul]
    exact hs _
  · rw [LinearMap.smul_apply, Set.indicator_of_notMem hq, zero_smul, map_zero]
    exact zero_mem _

/-- **`T_{w,0}` is the identity on spherical vectors.** -/
@[simp]
theorem splitHeckeOperator_zero_apply (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw 0 v = v := by
  rw [splitHeckeOperator, minusculeDiag_zero, Representation.doubleCosetOperator_def,
    TauCeti.doubleCoset_one_self]
  exact Representation.heckeOperator_indicator_self_apply
    (ρ := ρ.comp (ofSplitPlace E (Fin n) w hw))
    ((mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hv)

/-- **Semilinear intertwiners commute with `T_{w,j}`.** A `σ`-semilinear map `L` with
`L ∘ ρ(ι_w(x)) = ρ'(ι_w(x)) ∘ L` for every `x ∈ GL_n(E_w)` carries `T_{w,j}` for `ρ` to `T_{w,j}`
for `ρ'`. -/
theorem map_splitHeckeOperator_apply_semilinear {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}
    (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (j : ℕ) (v : W) :
    L (ρ.splitHeckeOperator w hw j v) = ρ'.splitHeckeOperator w hw j (L v) := by
  rw [splitHeckeOperator, splitHeckeOperator, doubleCosetOperator_def, doubleCosetOperator_def]
  refine (heckeOperator_apply_map_semilinear (ρ' := ρ'.comp (ofSplitPlace E (Fin n) w hw))
    (w.finite_support_indicator_doubleCoset_integralGL _) L (fun x _ ↦ hL x) v).trans ?_
  -- `σ` fixes the values `0` and `1` of the indicator function
  rw [← Set.indicator_comp_of_zero (map_zero σ), Pi.comp_one, map_one, Function.const_one]

/-- **Intertwiners commute with `T_{w,j}`.** A linear map `L` with
`L ∘ ρ(ι_w(x)) = ρ'(ι_w(x)) ∘ L` for every `x ∈ GL_n(E_w)` carries `T_{w,j}` for `ρ` to `T_{w,j}`
for `ρ'`. -/
theorem map_splitHeckeOperator_apply {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (j : ℕ) (v : W) :
    L (ρ.splitHeckeOperator w hw j v) = ρ'.splitHeckeOperator w hw j (L v) :=
  map_splitHeckeOperator_apply_semilinear hw L hL j v

/-- **Elements trivial at `w` and `conj w` commute with `T_{w,j}`.** -/
theorem splitHeckeOperator_apply_comm {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (j : ℕ) (v : W) :
    ρ g (ρ.splitHeckeOperator w hw j v) = ρ.splitHeckeOperator w hw j (ρ g v) :=
  map_splitHeckeOperator_apply hw (ρ g) (apply_ofSplitPlace_comm hw hg) j v

/-- **`T_{w,j}` commutes with elements integral at `w`, on vectors spherical at `w`.** If `v` is
spherical at `w` and the component of `g ∈ G_f` at `w` lies in `GL_n(𝒪_w)`, then
`T_{w,j} (ρ g v) = ρ g (T_{w,j} v)`. -/
theorem splitHeckeOperator_apply_comm_of_proj_mem (hv : v ∈ ρ.splitSphericalVectors w hw)
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : proj E (Fin n) w g ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) (j : ℕ) :
    ρ.splitHeckeOperator w hw j (ρ g v) = ρ g (ρ.splitHeckeOperator w hw j v) := by
  -- `g = k * c` with `k = ι_w(g_w) ∈ K_w` and `c` trivial at `w` and `conj w`.
  set k := ofSplitPlace E (Fin n) w hw (proj E (Fin n) w g)
  set c := cutComplPair E (Fin n) w g
  have hgkc : k * c = g := ofSplitPlace_proj_mul_cut_compl hw g
  have hc : c ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ :=
    cut_mem_supportedOn _ g
  have hk : k ∈ sphericalSubgroup E (Fin n) w hw :=
    (ofSplitPlace_mem_sphericalSubgroup_iff hw).2 hg
  have hfix {x : W} (hx : x ∈ ρ.splitSphericalVectors w hw) : ρ g x = ρ c x := by
    rw [← hgkc, map_mul, mul_apply_eq_comp, ← apply_ofSplitPlace_comm hw hc,
      (mem_splitSphericalVectors_iff hw).1 hx k hk]
  rw [hfix hv, hfix (splitHeckeOperator_apply_mem_splitSphericalVectors hw hv j),
    splitHeckeOperator_apply_comm hw hc]

/-- **`T_{w,j}` preserves the spherical part of level spaces.** If a subgroup `K` of `G_f` is
integral at `w` and `conj w`, `K` acts on `v` through a character `χ` and `v` is spherical at `w`,
then `K` acts on `T_{w,j} v` through `χ`. -/
theorem splitHeckeOperator_apply_mem_weightSpace (hv : v ∈ ρ.splitSphericalVectors w hw)
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace})
    {χ : K →* A} (hvK : v ∈ weightSpace (ρ.comp K.subtype) χ) (j : ℕ) :
    ρ.splitHeckeOperator w hw j v ∈ weightSpace (ρ.comp K.subtype) χ := by
  rw [mem_weightSpace] at hvK ⊢
  intro k
  have hk : proj E (Fin n) w k ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    mem_integralOn_iff.1 (hK k.property) w (Set.mem_insert _ _)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hvK ⊢
  rw [← splitHeckeOperator_apply_comm_of_proj_mem hw hv hk, hvK, map_smul]

/-- `T_{w,j}` keeps every submodule kept by the translations by `ι_w(GL_n(E_w))`. -/
theorem splitHeckeOperator_apply_mem {p : Submodule A W}
    (hp : ∀ x : GL (Fin n) (w.adicCompletion E), ∀ v ∈ p, ρ (ofSplitPlace E (Fin n) w hw x) v ∈ p)
    (j : ℕ) (hv : v ∈ p) : ρ.splitHeckeOperator w hw j v ∈ p := by
  obtain ⟨_, _, _, _, h⟩ := exists_splitHeckeOperator_eq hw ρ
  rw [h j, doubleCosetOperator_def]
  exact heckeOperator_apply_mem (ρ := ρ.comp _) (fun x _ _ hv ↦ hp x _ hv) hv

variable {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}

variable (ρ) in
/-- `T_{w,j}` on the vectors of a level `K` that contains `K_w` and is integral at `w` and
`conj w`. -/
noncomputable def splitHeckeOperatorRestrict (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (j : ℕ) :
    Module.End A (weightSpace (ρ.comp K.subtype) 1) :=
  (ρ.splitHeckeOperator w hw j).restrict fun _ hv ↦ splitHeckeOperator_apply_mem_weightSpace hw
    (weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le hw hKw hv) hK hv j

/-- The restricted operator acts as `T_{w,j}`. -/
@[simp]
theorem coe_splitHeckeOperatorRestrict_apply (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (j : ℕ)
    (v : weightSpace (ρ.comp K.subtype) 1) :
    (ρ.splitHeckeOperatorRestrict hw hKw hK j v : W) = ρ.splitHeckeOperator w hw j v := by
  rw [splitHeckeOperatorRestrict, LinearMap.coe_restrict_apply]

end Representation

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w}
  {B M : Type*} [CommRing B] [IsDomain B] [AddCommGroup M] [Module B M]
  [Module.IsTorsionFree B M] {τ : Representation B (finiteAdelicUnitaryGroup E ι) M}
  {χ : finiteAdelicUnitaryGroup E ι →* Bˣ} {m : M}

/-- A character `χ` by which `G_f` acts on a nonzero vector fixed by `K_w` is trivial on the unit
scalars at the split place `w`. -/
theorem linearCharacter_ofSplitPlace_scalar_eq_one (hm : m ≠ 0) (hχ : ∀ g, τ g m = (χ g : B) • m)
    (hK : ∀ x ∈ sphericalSubgroup E ι w hw, τ x m = m) {ξ : (w.adicCompletion E)ˣ}
    (hξ : Valued.v (ξ : w.adicCompletion E) = 1) :
    χ (ofSplitPlace E ι w hw (Matrix.GeneralLinearGroup.scalar ι ξ)) = 1 :=
  linearCharacter_eq_one_of_apply_eq_self hm (hχ _) <| hK _ <| by
    rw [sphericalSubgroup_eq hw]
    exact ⟨ofSplitPlace_scalar_mem_integralAdelicUnitaryGroup hw hξ,
      ofSplitPlace_mem_supportedOn hw _⟩

end Representation
