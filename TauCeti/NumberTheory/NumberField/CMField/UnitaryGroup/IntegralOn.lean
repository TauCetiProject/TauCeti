/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Set.Image
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Levels at a set of places and representatives of their cosets

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group and
`K₀ = G_f ∩ GL_n(Ô)` its integral subgroup. For a set `A` of finite places, the **level at `A`**
`K_A` (`TauCeti.finiteAdelicUnitaryGroup.integralOn E ι A`) is the subgroup of the `g ∈ G_f`
whose component `g_w` lies in `GL_n(𝒪_w)` at every place `w ∈ A`. It contains `K₀`, so it is
open, and it only depends on `A ∪ conj A`, because the components of `g ∈ G_f` at `w` and at
`conj w` determine each other.

Write `G_f^A` for the elements of `G_f` supported on `A ∪ conj A`
(`TauCeti.finiteAdelicUnitaryGroup.supportedOn E ι (A ∪ conjPlace ⁻¹' A)`). Every coset
`q ∈ G_f/K_A` has a representative in `G_f^A`: the cut along `A ∪ conj A` of a chosen member of
`q`, which agrees with that member at the places of `A ∪ conj A` and is `1` elsewhere
(`TauCeti.finiteAdelicUnitaryGroup.cosetRep`). Sums over `G_f/K_A` indexed by these
representatives, such as series of translates `Σ_q c(r(q)) y(g r(q))`, therefore only involve
elements with components at the places of `A ∪ conj A`. Two elements of `G_f^A` represent the
same coset exactly when they differ by an element of `K₀ ∩ G_f^A`; the representative of `q` lies
in `K₀` exactly when `q` is the trivial coset.

If `A₂` is disjoint from `A₁ ∪ conj A₁`, the cosets of the level at `A₁ ∪ A₂` are the pairs of a
coset at `A₁` and a coset at `A₂`
(`TauCeti.finiteAdelicUnitaryGroup.quotientIntegralOnUnionEquiv`), and the coset of a pair is
represented by the product of the representatives
(`TauCeti.finiteAdelicUnitaryGroup.bijective_mk_cosetRep_mul`). This is what makes sums over the
cosets of `K_A` multiplicative over disjoint sets of places.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.integralOn E ι A`: the level `K_A`.
* `TauCeti.finiteAdelicUnitaryGroup.cosetRep q`: the representative of `q ∈ G_f/K_A` supported on
  `A ∪ conj A`.
* `TauCeti.finiteAdelicUnitaryGroup.quotientIntegralOnUnionEquiv`: for `A₂` disjoint from
  `A₁ ∪ conj A₁`, the bijection `G_f/K_{A₁ ∪ A₂} ≃ G_f/K_{A₁} × G_f/K_{A₂}`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.integralOn_univ`: the level at all finite places is `K₀`.
* `TauCeti.finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn`: if
  `g ∈ K_A`, every entry of `g` is integral at every place `w ∈ A`.
* `TauCeti.finiteAdelicUnitaryGroup.valued_det_eq_one_of_mem_integralOn`: if `g ∈ K_A`, its
  determinant is a unit at every place of `A`.
* `TauCeti.finiteAdelicUnitaryGroup.integralOn_union_preimage_conjPlace`: `K_{A ∪ conj A} = K_A`.
* `TauCeti.finiteAdelicUnitaryGroup.supportedOn_le_integralOn_compl`: an element supported on `T`
  lies in `K_{Tᶜ}`.
* `TauCeti.finiteAdelicUnitaryGroup.mem_integralOn_iff_forall_entry_mem_adicCompletionIntegers`:
  `g ∈ K_A` exactly when the entries of `g` are integral at every place of `A ∪ conj A`.
* `TauCeti.finiteAdelicUnitaryGroup.isOpen_integralOn`: `K_A` is open.
* `TauCeti.finiteAdelicUnitaryGroup.exists_mem_smul_projectPlaces_eq_of_mem_integralOn`: `g ∈ K_S`
  acts on the vectors above `S ∪ conj S` as an element of `K₀`.
* `TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_comap_proj`: the level at `{w, conj w}` is
  the preimage of `GL_n(𝒪_w)` under `proj E ι w`.
* `TauCeti.finiteAdelicUnitaryGroup.mapEquiv_mem_integralOn_singleton_iff`: transport along an
  isomorphism of CM fields carrying `w` to `w'` maps the level at `w` onto the level at `w'`.
* `TauCeti.finiteAdelicUnitaryGroup.mk_cosetRep`: `cosetRep q` represents `q`.
* `TauCeti.finiteAdelicUnitaryGroup.mk_eq_mk_iff_of_mem_supportedOn`: two elements of `G_f^A`
  represent the same coset of `K_A` exactly when they differ by an element of `K₀ ∩ G_f^A`.
* `TauCeti.finiteAdelicUnitaryGroup.cosetRep_mem_integralAdelicUnitaryGroup_iff`: the
  representative of `q` lies in `K₀` exactly when `q` is the trivial coset.
* `TauCeti.finiteAdelicUnitaryGroup.apply_cosetRep_mk`: a function on `G_f^A` right invariant under
  `K₀ ∩ G_f^A` takes the same value at `u` and at the representative of `u K_A`.
* `TauCeti.finiteAdelicUnitaryGroup.injective_mk_cosetRep_of_subset`: for `B ⊆ A`, the
  representatives of distinct cosets at `B` represent distinct cosets at `A`.
* `TauCeti.finiteAdelicUnitaryGroup.eventually_mem_range_mk_cosetRep_inter`: every coset at `A`
  contains the representative of a coset at `A ∩ R` for large finite `R`.
* `TauCeti.finiteAdelicUnitaryGroup.mk_mul_eq_mk_iff`: for `A₂` disjoint from `A₁ ∪ conj A₁`, a
  product `u₁ u₂` with `u_i ∈ G_f^{A_i}` represents the coset of `g` at `A₁ ∪ A₂` exactly when each
  `u_i` represents the coset of `g` at `A_i`.
* `TauCeti.finiteAdelicUnitaryGroup.bijective_mk_cosetRep_mul`: for such `A₁`, `A₂`, the map
  `(q₁, q₂) ↦ r(q₁) r(q₂) K_{A₁ ∪ A₂}` is a bijection `G_f/K_{A₁} × G_f/K_{A₂} → G_f/K_{A₁ ∪ A₂}`.

## Attribution

The level at a set of places, the representatives of its cosets and the bijection for disjoint
sets of places follow `New.SiegelWeil.localLevel`, `New.SiegelWeil.cosetRep`,
`New.SiegelWeil.mk_cosetRep`, `New.SiegelWeil.mk_eq_mk_iff_of_supportedOn`,
`New.SiegelWeil.mk_mul_eq_mk_iff` and `New.SiegelWeil.bijective_mk_cosetRep_mul` in the file
`src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The
formalization here is written independently, on the supports and cuts of
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support`.

`TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_comap_proj` is adapted from
`New.isLocalRetraction_ofSplitPlace` in `src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean`
of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

`TauCeti.finiteAdelicUnitaryGroup.mapEquiv_mem_integralOn_singleton_iff` is adapted from
`New.map_locMap_mem_intGL_iff` in `src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean, Copyright 2026 Anthropic, PBC).

`apply_cosetRep_mk`, `injective_mk_cosetRep_of_subset` and `eventually_mem_range_mk_cosetRep_inter`
are adapted from `New.SiegelWeil.vacuumCoeff_cosetRep_mk` and
`New.SiegelWeil.cosetRep_injective_of_subset` in
`src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean` and from
`New.SiegelWeil.eventually_mem_range_cosetRep_inter` in
`src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean` of leanprover-community/riemann-hypothesis
at bc0e48a9c6, which descends from grh-lean.

`mem_integralOn_iff_forall_entry_mem_adicCompletionIntegers` is adapted from
`New.SiegelWeil.mem_localLevel_of_inv` in `src/Lib/SiegelWeil/RallisInner/DualDatum.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6`.

`TauCeti.finiteAdelicUnitaryGroup.exists_mem_smul_projectPlaces_eq_of_mem_integralOn` is adapted
from the reduction to the places of `S ∪ conj S` in `New.Space.omega_projOn` in
`src/Lib/Weil/Construction/VacuumProjections.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-! ### The level at a set of places -/

variable (E ι) in
/-- The **level at a set `A` of finite places**: the subgroup `K_A` of the elements of `G_f` whose
component `g_w` lies in `GL_n(𝒪_w)` at every place `w ∈ A`. -/
def integralOn (A : Set (HeightOneSpectrum (𝓞 E))) : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  ⨅ w ∈ A, (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range.comap
    (proj E ι w)

/-- `g` lies in the level at `A` exactly when `g_w ∈ GL_n(𝒪_w)` at every place `w ∈ A`. -/
@[simp low]
theorem mem_integralOn_iff {A : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ integralOn E ι A ↔ ∀ w ∈ A, proj E ι w g ∈
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  simp only [integralOn, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- If `g ∈ K_A`, then every entry of `g` is integral at every place `w ∈ A`. -/
theorem entry_mem_adicCompletionIntegers_of_mem_integralOn {A : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ integralOn E ι A)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ A) (i j : ι) :
    ((g : GL ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) :
      Matrix ι ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) i j w ∈
        w.adicCompletionIntegers E := by
  rw [← proj_apply w g i j]
  exact ((GeneralLinearGroup.mem_range_map_subtype_iff
    (w.adicCompletionIntegers E).toSubring).1 (mem_integralOn_iff.1 hg w hw)).1 i j

/-- If `g ∈ K_A`, then the determinant of `g` is a unit at every place `w ∈ A`. -/
theorem valued_det_eq_one_of_mem_integralOn {A : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ integralOn E ι A) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ A) :
    Valued.v (((GeneralLinearGroup.det (g : GL ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) :
      IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) w) = 1 := by
  obtain ⟨y, hy⟩ := mem_integralOn_iff.1 hg w hw
  rw [← val_det_proj, ← hy, GeneralLinearGroup.val_det_map]
  exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 y.det.isUnit

/-- The level at a larger set of places is smaller. -/
theorem integralOn_antitone : Antitone (integralOn E ι) := fun _ _ hAB _ hg ↦
  mem_integralOn_iff.2 fun w hw ↦ mem_integralOn_iff.1 hg w (hAB hw)

/-- The level at the empty set of places is all of `G_f`. -/
@[simp]
theorem integralOn_empty : integralOn E ι ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_integralOn_iff.2 fun _ hw ↦ (Set.notMem_empty _ hw).elim

/-- The level at all finite places is the integral subgroup `K₀`. -/
@[simp]
theorem integralOn_univ : integralOn E ι Set.univ = integralAdelicUnitaryGroup E ι := by
  ext g
  simp only [mem_integralOn_iff, Set.mem_univ, true_imp_iff,
    mem_integralAdelicUnitaryGroup_iff_forall_place]

/-- The level at `A ∪ B` is the intersection of the levels at `A` and at `B`. -/
theorem integralOn_union (A B : Set (HeightOneSpectrum (𝓞 E))) :
    integralOn E ι (A ∪ B) = integralOn E ι A ⊓ integralOn E ι B := by
  rw [integralOn, integralOn, integralOn, iInf_union]

/-- The integral subgroup `K₀` lies in the level at every set of places. -/
theorem integralAdelicUnitaryGroup_le_integralOn (A : Set (HeightOneSpectrum (𝓞 E))) :
    integralAdelicUnitaryGroup E ι ≤ integralOn E ι A :=
  integralOn_univ (E := E) (ι := ι) ▸ integralOn_antitone (Set.subset_univ A)

/-- An element of `G_f` supported on `T` is integral at every place outside `T`. -/
theorem supportedOn_le_integralOn_compl (T : Set (HeightOneSpectrum (𝓞 E))) :
    supportedOn E ι T ≤ integralOn E ι Tᶜ := fun _ hg ↦
  mem_integralOn_iff.2 fun w hw ↦ (mem_supportedOn_iff.1 hg w hw).symm ▸ one_mem _

/-- The level at the conjugate of `A` is the level at `A`. -/
@[simp]
theorem integralOn_preimage_conjPlace (A : Set (HeightOneSpectrum (𝓞 E))) :
    integralOn E ι (conjPlace ⁻¹' A) = integralOn E ι A := by
  ext g
  simp only [mem_integralOn_iff, Set.mem_preimage]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ (proj_conjPlace_mem_range_iff g w).1 (h _ hw)⟩
  rw [← conjPlace_conjPlace w] at hw ⊢
  exact (proj_conjPlace_mem_range_iff g _).2 (h _ hw)

/-- The level at `A ∪ conj A` is the level at `A`. -/
theorem integralOn_union_preimage_conjPlace (A : Set (HeightOneSpectrum (𝓞 E))) :
    integralOn E ι (A ∪ conjPlace ⁻¹' A) = integralOn E ι A := by
  rw [integralOn_union, integralOn_preimage_conjPlace, inf_idem]

/-- `g` lies in the level at `A` exactly when every entry of `g` is integral at every place of
`A ∪ conj A`. -/
theorem mem_integralOn_iff_forall_entry_mem_adicCompletionIntegers
    {A : Set (HeightOneSpectrum (𝓞 E))} {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ integralOn E ι A ↔ ∀ w ∈ A ∪ conjPlace ⁻¹' A, ∀ i j,
      ((g : GL ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) :
        Matrix ι ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) i j w ∈
          w.adicCompletionIntegers E := by
  refine ⟨fun hg w hw ↦ entry_mem_adicCompletionIntegers_of_mem_integralOn
    (by rwa [integralOn_union_preimage_conjPlace]) hw, fun h ↦ ?_⟩
  -- The entries of `g⁻¹ = g*` at `w` are conjugates of entries of `g` at `conj w`.
  refine mem_integralOn_iff.2 fun w hw ↦ (GeneralLinearGroup.mem_range_map_subtype_iff
    (w.adicCompletionIntegers E).toSubring).2 ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [ValuationSubring.mem_toSubring, proj_apply]
    exact h w (Or.inl hw) i j
  · have hw' : w.conjPlace ∈ A ∪ conjPlace ⁻¹' A :=
      Or.inr (by rwa [Set.mem_preimage, conjPlace_conjPlace])
    have h_conj := h _ hw' j i
    rw [mem_adicCompletionIntegers] at h_conj
    rw [ValuationSubring.mem_toSubring, ← map_inv, proj_apply, InvMemClass.coe_inv,
      coe_inv_eq_star_of_mem_unitarySubgroup g.property, Matrix.star_apply,
      mem_adicCompletionIntegers, FiniteAdeleRing.valued_star_apply]
    exact h_conj

/-- Integrality of `g ∈ G_f` on `{w, w.conjPlace}` is equivalent to integrality of
`proj E ι w g`. -/
theorem integralOn_pair_eq_comap_proj (w : HeightOneSpectrum (𝓞 E)) :
    integralOn E ι {w, w.conjPlace} =
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range.comap
        (proj E ι w) := by
  ext g
  simp only [mem_integralOn_iff, Subgroup.mem_comap, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h w (Or.inl rfl), fun h v hv ↦ ?_⟩
  rcases hv with rfl | rfl
  · exact h
  · exact (proj_conjPlace_mem_range_iff g w).mpr h

/-- Transport along `e : K ≃+* L` carrying `w` to `w'` maps the level `K_{w}` onto `K_{w'}`. -/
theorem mapEquiv_mem_integralOn_singleton_iff {K L : Type*} [Field K] [NumberField K]
    [IsCMField K] [Field L] [NumberField L] [IsCMField L] (e : K ≃+* L)
    {w : HeightOneSpectrum (𝓞 K)} {w' : HeightOneSpectrum (𝓞 L)}
    (hw : ∀ x, w'.valuation L (e x) = w.valuation K x)
    {g : finiteAdelicUnitaryGroup K ι} :
    mapEquiv ι e g ∈ integralOn L ι {w'} ↔ g ∈ integralOn K ι {w} := by
  simp only [mem_integralOn_iff, Set.mem_singleton_iff, forall_eq, proj_mapEquiv e hw]
  -- `ValuationSubring.subtype A` is by definition the inclusion of the subring `A.toSubring`
  exact GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := (w.adicCompletionIntegers K).toSubring) (s := (w'.adicCompletionIntegers L).toSubring)
    fun _ ↦ adicCompletionCongr_mem_adicCompletionIntegers_iff hw

/-- The level at any set of places is open, as it contains the open subgroup `K₀`. -/
theorem isOpen_integralOn (A : Set (HeightOneSpectrum (𝓞 E))) :
    IsOpen (integralOn E ι A : Set (finiteAdelicUnitaryGroup E ι)) :=
  Subgroup.isOpen_mono (integralAdelicUnitaryGroup_le_integralOn A)
    (isOpen_integralAdelicUnitaryGroup E ι)

/-- Membership in the level at `A` only sees the components at the places of `A`: if `k` is
trivial at every place of `A`, then `a k b ∈ K_A` exactly when `a b ∈ K_A`. -/
theorem mul_mul_mem_integralOn_iff {A : Set (HeightOneSpectrum (𝓞 E))}
    {k : finiteAdelicUnitaryGroup E ι} (hk : ∀ w ∈ A, proj E ι w k = 1)
    {a b : finiteAdelicUnitaryGroup E ι} :
    a * k * b ∈ integralOn E ι A ↔ a * b ∈ integralOn E ι A := by
  simp only [mem_integralOn_iff]
  refine forall₂_congr fun w hw ↦ ?_
  rw [map_mul, map_mul, hk w hw, mul_one, map_mul]

/-! ### Cuts and the cosets of a level -/

/-- Cutting `g` along a set `S ⊇ A` stable under conjugation does not change its coset modulo the
level at `A`. -/
theorem mk_cut {A S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (hAS : A ⊆ S)
    (g : finiteAdelicUnitaryGroup E ι) :
    (cut E ι S hS g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = g := by
  refine QuotientGroup.eq.2 (mem_integralOn_iff.2 fun w hw ↦ ?_)
  rw [map_mul, map_inv, proj_cut_of_mem hS g (hAS hw), inv_mul_cancel]
  exact one_mem _

/-- For a set `S` stable under conjugation, the cut of `g` along `S` lies in `K₀` exactly when `g`
lies in the level at `S`. -/
theorem cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    {g : finiteAdelicUnitaryGroup E ι} :
    cut E ι S hS g ∈ integralAdelicUnitaryGroup E ι ↔ g ∈ integralOn E ι S := by
  rw [cut_mem_integralAdelicUnitaryGroup_iff_forall_mem_range, mem_integralOn_iff]

open IsDedekindDomain.FiniteAdeleRing in
open scoped NumberField.AdeleRing in
/-- **Integrality at `S` through a cut.** If `g ∈ G_f` has `g_w ∈ GL_n(𝒪_w)` at every place
`w ∈ S`, there is `k ∈ K₀` with `g · e_T y = e_T (k y)` for every vector `y`, where `e_T` is the
projection onto the places of `T = S ∪ conj S`. (The proof takes for `k` the cut of `g` along
`T`.) -/
theorem exists_mem_smul_projectPlaces_eq_of_mem_integralOn {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ integralOn E ι S) :
    ∃ k ∈ integralAdelicUnitaryGroup E ι, ∀ y : ι → 𝔸ᶠ[E],
      g • projectPlaces (S ∪ conjPlace ⁻¹' S) y = projectPlaces (S ∪ conjPlace ⁻¹' S) (k • y) := by
  have hT : conjPlace ⁻¹' (S ∪ conjPlace ⁻¹' S) = S ∪ conjPlace ⁻¹' S :=
    Function.Involutive.preimage_union_preimage conjPlace_conjPlace S
  refine ⟨cut E ι _ hT g, (cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hT).2
    (by rwa [integralOn_union_preimage_conjPlace]), fun y ↦ ?_⟩
  have he := isIdempotentElem_indicatorOne (K := E) (S ∪ conjPlace ⁻¹' S)
  simp only [projectPlaces_eq_smul, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
    coe_cut, ← mulVec_smul, he.val_cutGL_mulVec_smul]

/-- Two elements supported on `A ∪ conj A` represent the same coset of the level at `A` exactly
when they differ by an element of `K₀` supported on `A ∪ conj A`. -/
theorem mk_eq_mk_iff_of_mem_supportedOn {A : Set (HeightOneSpectrum (𝓞 E))}
    {u u' : finiteAdelicUnitaryGroup E ι} (hu : u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A))
    (hu' : u' ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) :
    (u : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = u' ↔
      u⁻¹ * u' ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) := by
  have hS := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  have hv : u⁻¹ * u' ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) := mul_mem (inv_mem hu) hu'
  -- An element supported on `A ∪ conj A` is its own cut there.
  have hK : u⁻¹ * u' ∈ integralAdelicUnitaryGroup E ι ↔ u⁻¹ * u' ∈ integralOn E ι A := by
    conv_lhs => rw [← (cut_eq_self_iff hS).2 hv]
    rw [cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn, integralOn_union_preimage_conjPlace]
  rw [QuotientGroup.eq, Subgroup.mem_inf, hK, and_iff_left hv]

/-! ### Representatives of the cosets of a level -/

/-- The **representative of a coset** `q` of the level at `A`: the cut along `A ∪ conj A` of a
chosen member of `q`, with the components of that member at the places of `A ∪ conj A` and `1`
elsewhere. It represents `q` (`mk_cosetRep`) and is supported on `A ∪ conj A`
(`cosetRep_mem_supportedOn`). -/
def cosetRep {A : Set (HeightOneSpectrum (𝓞 E))}
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) : finiteAdelicUnitaryGroup E ι :=
  cut E ι (A ∪ conjPlace ⁻¹' A) (Function.Involutive.preimage_union_preimage conjPlace_conjPlace A)
    q.out

/-- The representative of `q` is the cut along `A ∪ conj A` of the chosen member `q.out`. -/
theorem cosetRep_def {A : Set (HeightOneSpectrum (𝓞 E))}
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    cosetRep q = cut E ι (A ∪ conjPlace ⁻¹' A)
      (Function.Involutive.preimage_union_preimage conjPlace_conjPlace A) q.out :=
  (rfl)

variable {A : Set (HeightOneSpectrum (𝓞 E))}

/-- The representative of `q` represents `q`. -/
@[simp]
theorem mk_cosetRep (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    (cosetRep q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = q := by
  rw [cosetRep_def, mk_cut _ Set.subset_union_left, QuotientGroup.out_eq']

/-- Distinct cosets have distinct representatives. -/
theorem cosetRep_injective :
    Function.Injective (cosetRep : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A → _) :=
  Function.LeftInverse.injective mk_cosetRep

/-- The representative of `q` is supported on `A ∪ conj A`. -/
@[simp]
theorem cosetRep_mem_supportedOn (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    cosetRep q ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) := by
  rw [cosetRep_def]
  exact cut_mem_supportedOn _ _

/-- At a place of `A ∪ conj A`, the representative of `q` has the component of the chosen member
`q.out`. -/
theorem proj_cosetRep_of_mem (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ A ∪ conjPlace ⁻¹' A) :
    proj E ι w (cosetRep q) = proj E ι w q.out := by
  rw [cosetRep_def, proj_cut_of_mem _ _ hw]

/-- Away from `A ∪ conj A`, the representative of `q` has component `1`. -/
theorem proj_cosetRep_of_notMem (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ A ∪ conjPlace ⁻¹' A) :
    proj E ι w (cosetRep q) = 1 :=
  mem_supportedOn_iff.1 (cosetRep_mem_supportedOn q) w hw

/-- An element `u` supported on `A ∪ conj A` differs from the representative of its coset by an
element of `K₀` supported on `A ∪ conj A`. -/
theorem inv_mul_cosetRep_mem {u : finiteAdelicUnitaryGroup E ι}
    (hu : u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) :
    u⁻¹ * cosetRep (u : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) ∈
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) :=
  (mk_eq_mk_iff_of_mem_supportedOn hu (cosetRep_mem_supportedOn _)).1 (mk_cosetRep _).symm

/-- The representative of `q` lies in `K₀` exactly when `q` is the trivial coset `K_A`. -/
theorem cosetRep_mem_integralAdelicUnitaryGroup_iff
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    cosetRep q ∈ integralAdelicUnitaryGroup E ι ↔
      q = ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
  rw [cosetRep_def, cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn,
    integralOn_union_preimage_conjPlace, QuotientGroup.out_mem_iff]

/-! ### Representatives for subsets of places -/

section Subsets

variable {B : Set (HeightOneSpectrum (𝓞 E))} {X : Type*} {f : finiteAdelicUnitaryGroup E ι → X}

/-- Let `f(u k) = f(u)` for `u` supported on `A ∪ conj A` and `k ∈ K₀` supported there. Then `f`
takes the same value at `u` and at the representative of the coset `u K_A`. -/
theorem apply_cosetRep_mk
    (hf : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
        f (u * k) = f u)
    {u : finiteAdelicUnitaryGroup E ι} (hu : u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) :
    f (cosetRep (u : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) = f u := by
  simpa only [mul_inv_cancel_left] using hf u hu _ (inv_mul_cosetRep_mem hu)

/-- For `B ⊆ A`, sending a coset of `K_B` to the coset of its representative modulo `K_A` is
injective. -/
theorem injective_mk_cosetRep_of_subset (h : B ⊆ A) :
    Function.Injective fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B ↦
      (cosetRep q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :=
  Function.LeftInverse.injective (g := Subgroup.quotientMapOfLE (integralOn_antitone h))
    fun q ↦ by rw [Subgroup.quotientMapOfLE_apply_mk, mk_cosetRep]

/-- The representative of a coset of `K_B` is supported on `A ∪ conj A` for `B ⊆ A`. -/
theorem cosetRep_mem_supportedOn_of_subset (h : B ⊆ A)
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B) :
    cosetRep q ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) :=
  supportedOn_mono (Set.union_subset_union h (Set.preimage_mono h)) (cosetRep_mem_supportedOn q)

/-- The representatives of the cosets of the level at `A` represent every coset of the level at
`A ∪ conj A` exactly once: the two levels are equal. -/
theorem bijective_mk_cosetRep_union_preimage_conjPlace (A : Set (HeightOneSpectrum (𝓞 E))) :
    Function.Bijective fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      (cosetRep q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∪ conjPlace ⁻¹' A)) := by
  refine ⟨injective_mk_cosetRep_of_subset Set.subset_union_left, fun q ↦ ?_⟩
  induction q using QuotientGroup.induction_on with | H g => ?_
  refine ⟨g, QuotientGroup.eq.2 ?_⟩
  rw [integralOn_union_preimage_conjPlace]
  exact QuotientGroup.eq.1 (mk_cosetRep _)

/-- For every `g ∈ G_f` and every large enough finite set `R` of finite places, the coset `g K_A`
contains the representative of a coset of the level at `A ∩ R`. -/
theorem eventually_mem_range_mk_cosetRep_inter (A : Set (HeightOneSpectrum (𝓞 E)))
    (g : finiteAdelicUnitaryGroup E ι) :
    ∀ᶠ R : Finset (HeightOneSpectrum (𝓞 E)) in Filter.atTop,
      (g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) ∈
        Set.range fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ R) ↦
          (cosetRep q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
  have h_finite := Filter.eventually_cofinite.1 (eventually_proj_mem_range g)
  filter_upwards [Filter.eventually_ge_atTop h_finite.toFinset] with R hR
  set r := cosetRep (g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ R)) with hr_def
  have hr : r⁻¹ * g ∈ integralOn E ι ((A ∩ R) ∪ conjPlace ⁻¹' (A ∩ R)) := by
    rw [integralOn_union_preimage_conjPlace]
    exact QuotientGroup.eq.1 (mk_cosetRep _)
  refine ⟨g, QuotientGroup.eq.2 (mem_integralOn_iff.2 fun w hw ↦ ?_)⟩
  by_cases hwR : w ∈ (A ∩ R) ∪ conjPlace ⁻¹' (A ∩ R)
  · exact mem_integralOn_iff.1 hr w hwR
  · -- Here `r` has component `1` and `g` is integral, as `w` lies outside `R`.
    have hw_notMem : w ∉ R := fun h ↦ hwR (Or.inl ⟨hw, h⟩)
    rw [← hr_def, map_mul, map_inv, proj_cosetRep_of_notMem _ hwR, inv_one, one_mul]
    exact by_contra fun h ↦ hw_notMem (hR (h_finite.mem_toFinset.2 h))

end Subsets

/-- For `B ⊆ A` and `q ∈ G_f / K_B`, `cosetRep q` and the representative of its coset modulo `K_A`
differ on the right by an element of `K₀ ∩ G_f^A`. -/
theorem inv_mul_cosetRep_mk_cosetRep_mem_of_subset {B : Set (HeightOneSpectrum (𝓞 E))}
    (hBA : B ⊆ A) (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B) :
    (cosetRep q)⁻¹ * cosetRep ((cosetRep q : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) ∈
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) :=
  inv_mul_cosetRep_mem (supportedOn_mono
    (Set.union_subset_union hBA (Set.preimage_mono hBA)) (cosetRep_mem_supportedOn q))

/-- **Summability over a subset of places.** For `B ⊆ A`, if `c` is right invariant under
`K₀ ∩ G_f^A` on `G_f^A` and `‖c(r(q))‖` is summable over `G_f / K_A`, then it is summable over
`G_f / K_B`. -/
theorem summable_norm_cosetRep_of_subset {c : finiteAdelicUnitaryGroup E ι → ℂ}
    {B : Set (HeightOneSpectrum (𝓞 E))} (hBA : B ⊆ A)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B ↦ ‖c (cosetRep q)‖ := by
  refine (hc.comp_injective (injective_mk_cosetRep_of_subset hBA)).congr fun q ↦ ?_
  have hu : cosetRep q ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) :=
    supportedOn_mono (Set.union_subset_union hBA (Set.preimage_mono hBA))
      (cosetRep_mem_supportedOn q)
  have hk := inv_mul_cosetRep_mk_cosetRep_mem_of_subset hBA q
  have h_eq : c (cosetRep ((cosetRep q : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) = c (cosetRep q) := by
    rw [← mul_inv_cancel_left (cosetRep q) (cosetRep _), hc_right _ hk _ hu]
  simp only [Function.comp_apply, h_eq]

/-- Every coset `q ∈ G_f / K_A` is represented by the coset representative of its image modulo
`K_{A ∩ S}` for all sufficiently large finite sets `S` of places. -/
theorem exists_finset_mk_cosetRep_inter_eq
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 E)), ∀ S : Finset (HeightOneSpectrum (𝓞 E)),
      S₀ ⊆ S →
        ∃ qS : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ (S : Set _)),
          ((cosetRep qS : finiteAdelicUnitaryGroup E ι) :
            finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = q := by
  classical
  -- The set of finite places where `cosetRep q` is not integral is finite.
  have hfin : {w : HeightOneSpectrum (𝓞 E) |
      proj E ι w (cosetRep q) ∉
        (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range}.Finite := by
    have h1 : ∀ i j : ι, {w : HeightOneSpectrum (𝓞 E) |
        ((cosetRep q : GL ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) :
          Matrix ι ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) i j w ∉
          w.adicCompletionIntegers E}.Finite := fun i j ↦
      (((cosetRep q : GL ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) :
        Matrix ι ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) i j).property
    have h2 : ∀ i j : ι, {w : HeightOneSpectrum (𝓞 E) |
        (((cosetRep q)⁻¹ : GL ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) :
          Matrix ι ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) i j w ∉
          w.adicCompletionIntegers E}.Finite := fun i j ↦
      ((((cosetRep q)⁻¹ : GL ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) :
        Matrix ι ι (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)) i j).property
    refine ((Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ (h1 i j).union (h2 i j))).subset
      fun w hw ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
      not_not] at hnot
    apply hw
    exact (GeneralLinearGroup.mem_range_map_subtype_iff (w.adicCompletionIntegers E).toSubring).2
      ⟨fun i j ↦ by simpa [proj_apply] using (hnot i j).1,
       fun i j ↦ by simpa [← map_inv, proj_apply] using (hnot i j).2⟩
  -- Take `S₀` to be that finite bad set. For any `S ⊇ S₀`, the representative of `q`
  -- itself, read modulo the finer level `K_{A ∩ S}`, serves as the required `qS`.
  refine ⟨hfin.toFinset, fun S hS ↦ ?_⟩
  let qS : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ (S : Set _)) :=
    ((cosetRep q : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ (S : Set _)))
  refine ⟨qS, ?_⟩
  rw [← mk_cosetRep q]
  refine QuotientGroup.eq.2 (mem_integralOn_iff.2 fun w hwA ↦ ?_)
  -- Integrality at `w ∈ A` is checked by cases: if `w ∈ S` it is immediate from
  -- `mk_cosetRep qS`; if `conjPlace w ∈ A ∩ S` it follows by conjugation symmetry;
  -- otherwise `cosetRep qS` is trivial at `w` and `cosetRep q` is integral at `w`
  -- because `w ∉ S₀ ⊆ S`.
  by_cases hwS : w ∈ S
  · have hmk : (cosetRep qS)⁻¹ * cosetRep q ∈ integralOn E ι (A ∩ (S : Set _)) :=
      QuotientGroup.eq.1 (mk_cosetRep qS)
    exact mem_integralOn_iff.1 hmk w ⟨hwA, hwS⟩
  · by_cases hwC : conjPlace w ∈ A ∩ (S : Set _)
    · have hmk : (cosetRep qS)⁻¹ * cosetRep q ∈ integralOn E ι (A ∩ (S : Set _)) :=
        QuotientGroup.eq.1 (mk_cosetRep qS)
      exact (proj_conjPlace_mem_range_iff _ w).1 (mem_integralOn_iff.1 hmk (conjPlace w) hwC)
    · have hnot : w ∉ (A ∩ (S : Set _)) ∪ conjPlace ⁻¹' (A ∩ (S : Set _)) :=
        fun hmem ↦ hmem.elim (fun h1 ↦ hwS h1.2) (fun h2 ↦ hwC h2)
      have hqS1 : proj E ι w (cosetRep qS) = 1 := proj_cosetRep_of_notMem qS hnot
      have hq_int : proj E ι w (cosetRep q) ∈
          (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
        by_contra hbad
        exact hwS (hS (hfin.mem_toFinset.2 hbad))
      simpa [map_mul, map_inv, hqS1] using hq_int


/-! ### Cosets at two disjoint sets of places -/

section Union

variable {A₁ A₂ : Set (HeightOneSpectrum (𝓞 E))}

/-- **Cosets at two disjoint sets of places.** Let `A₂` be disjoint from `A₁ ∪ conj A₁`, and let
`u₁`, `u₂` be supported on `A₁ ∪ conj A₁` and on `A₂ ∪ conj A₂`. Then `u₁ u₂` represents the coset
of `g` modulo the level at `A₁ ∪ A₂` exactly when `u₁` represents the coset of `g` modulo the level
at `A₁` and `u₂` represents the coset of `g` modulo the level at `A₂`. -/
theorem mk_mul_eq_mk_iff (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    {u₁ u₂ : finiteAdelicUnitaryGroup E ι} (hu₁ : u₁ ∈ supportedOn E ι (A₁ ∪ conjPlace ⁻¹' A₁))
    (hu₂ : u₂ ∈ supportedOn E ι (A₂ ∪ conjPlace ⁻¹' A₂)) (g : finiteAdelicUnitaryGroup E ι) :
    ((u₁ * u₂ : finiteAdelicUnitaryGroup E ι) : finiteAdelicUnitaryGroup E ι ⧸
        integralOn E ι (A₁ ∪ A₂)) = g ↔
      (u₁ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) = g ∧
        (u₂ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂) = g := by
  -- At the places of `A₁` the component of `u₂` is `1`, and at those of `A₂` that of `u₁` is.
  have h₁ (w) (hw : w ∈ A₁) : proj E ι w ((u₁ * u₂)⁻¹ * g) = proj E ι w (u₁⁻¹ * g) := by
    have hu₂w := mem_supportedOn_iff.1 hu₂ w <| Set.disjoint_left.1
      (Function.Involutive.disjoint_union_preimage conjPlace_conjPlace h) hw
    simp only [_root_.mul_inv_rev, map_mul, map_inv, hu₂w, inv_one, one_mul]
  have h₂ (w) (hw : w ∈ A₂) : proj E ι w ((u₁ * u₂)⁻¹ * g) = proj E ι w (u₂⁻¹ * g) := by
    have hu₁w := mem_supportedOn_iff.1 hu₁ w (Set.disjoint_right.1 h hw)
    simp only [_root_.mul_inv_rev, map_mul, map_inv, hu₁w, inv_one, mul_one]
  simp only [QuotientGroup.eq, mem_integralOn_iff, Set.mem_union, or_imp, forall_and]
  exact and_congr (forall₂_congr fun w hw ↦ by rw [h₁ w hw])
    (forall₂_congr fun w hw ↦ by rw [h₂ w hw])

variable (E ι) in
/-- **The cosets at two disjoint sets of places.** If `A₂` is disjoint from `A₁ ∪ conj A₁`, the
natural map `G_f/K_{A₁ ∪ A₂} → G_f/K_{A₁} × G_f/K_{A₂}` is a bijection; its inverse sends
`(q₁, q₂)` to the coset of `r(q₁) r(q₂)` (`quotientIntegralOnUnionEquiv_symm_apply`). -/
def quotientIntegralOnUnionEquiv (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂) :
    finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂) ≃
      (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
        (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂) where
  toFun q := (Subgroup.quotientMapOfLE (integralOn_antitone Set.subset_union_left) q,
    Subgroup.quotientMapOfLE (integralOn_antitone Set.subset_union_right) q)
  invFun p := ((cosetRep p.1 * cosetRep p.2 : finiteAdelicUnitaryGroup E ι) :
    finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂))
  left_inv q := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    simp only [Subgroup.quotientMapOfLE_apply_mk]
    exact (mk_mul_eq_mk_iff h (cosetRep_mem_supportedOn _) (cosetRep_mem_supportedOn _) g).2
      ⟨mk_cosetRep _, mk_cosetRep _⟩
  right_inv p := by
    obtain ⟨h₁, h₂⟩ := (mk_mul_eq_mk_iff h (cosetRep_mem_supportedOn p.1)
      (cosetRep_mem_supportedOn p.2) (cosetRep p.1 * cosetRep p.2)).1 rfl
    rw [mk_cosetRep] at h₁ h₂
    simp only [Subgroup.quotientMapOfLE_apply_mk, ← h₁, ← h₂]

/-- The bijection of cosets at two disjoint sets of places sends the coset of `g` to the pair of
its cosets. -/
@[simp]
theorem quotientIntegralOnUnionEquiv_apply_mk (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    (g : finiteAdelicUnitaryGroup E ι) :
    quotientIntegralOnUnionEquiv E ι h g = ((g : finiteAdelicUnitaryGroup E ι ⧸
      integralOn E ι A₁), (g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂)) := by
  simp only [quotientIntegralOnUnionEquiv, Equiv.coe_fn_mk, Subgroup.quotientMapOfLE_apply_mk]

/-- The inverse of the bijection of cosets at two disjoint sets of places sends `(q₁, q₂)` to the
coset of the product of the representatives. -/
@[simp]
theorem quotientIntegralOnUnionEquiv_symm_apply (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    (p : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
      (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂)) :
    (quotientIntegralOnUnionEquiv E ι h).symm p =
      ((cosetRep p.1 * cosetRep p.2 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂)) := by
  simp only [quotientIntegralOnUnionEquiv, Equiv.coe_fn_symm_mk]

/-- **Products of representatives.** If `A₂` is disjoint from `A₁ ∪ conj A₁`, then
`(q₁, q₂) ↦ r(q₁) r(q₂) K_{A₁ ∪ A₂}` is a bijection `G_f/K_{A₁} × G_f/K_{A₂} → G_f/K_{A₁ ∪ A₂}`. -/
theorem bijective_mk_cosetRep_mul (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂) :
    Function.Bijective fun p : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
        (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂) ↦
      ((cosetRep p.1 * cosetRep p.2 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂)) :=
  (quotientIntegralOnUnionEquiv E ι h).symm.bijective

end Union

end TauCeti.finiteAdelicUnitaryGroup
