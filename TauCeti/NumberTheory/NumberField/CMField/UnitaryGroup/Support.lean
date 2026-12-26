/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.Data.Set.Image
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Idempotent
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import TauCeti.Topology.Compactness.Compact

/-!
# Supports of elements of the finite adelic unitary group

Let `E` be a CM field and `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`). An element `g ∈ G_f` is **supported on** a set `S` of finite
places if its component `g_w` is `1` at every finite place `w ∉ S`; these elements form a subgroup
`TauCeti.finiteAdelicUnitaryGroup.supportedOn E ι S`. Being trivial on `S` is being supported on
the complement of `S`.

For a set `S` of finite places stable under conjugation `w ↦ conj w`, the **cut**
`TauCeti.finiteAdelicUnitaryGroup.cut E ι S hS g` of `g ∈ G_f` along `S` is the element with
component `g_w` at the places `w ∈ S` and `1` elsewhere. It is `e_S • g + (1 - e_S) • 1` for the
idempotent `e_S ∈ 𝔸_f` with component `1` on `S` and `0` elsewhere
(`IsDedekindDomain.FiniteAdeleRing.indicatorOne`); conjugation fixes `e_S` because `S` is stable,
so cutting preserves `G_f`. Cutting is a group endomorphism of `G_f`, and `g` is the product of
its cuts along `S` and along the complement of `S`. Since the components at `w` and `conj w` of an
element of `G_f` determine each other (`TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace`), the
supports that occur for such a decomposition are naturally the sets stable under conjugation, and
an arbitrary set `S` is replaced by `S ∪ conj S`.

These decompositions reduce statements about `G_f` to finitely many places: they relate `G_f` to
its integral subgroup `K₀` and to its elements supported at a single place and its conjugate.
By compactness of `K₀`, every open subgroup of `G_f`, such as a level, contains the elements of
`K₀` trivial on some finite set `S` of places. It also contains the elements of `K₀` supported on
`{w, conj w}` when `w, conj w ∉ S`. Thus vectors fixed by the level are fixed by these subgroups.
A **local retraction** (`TauCeti.finiteAdelicUnitaryGroup.IsLocalRetraction`) is a
section/retraction pair `(a, r)` between a group `H` and `G_f` whose composite `a ∘ r` matches
the canonical cut along `S ∪ conj S`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.supportedOn E ι S`: the subgroup of the `g ∈ G_f` with
  `g_w = 1` for every finite place `w ∉ S`.
* `TauCeti.finiteAdelicUnitaryGroup.cut E ι S hS`: for `S` stable under conjugation
  (`hS : conjPlace ⁻¹' S = S`), the endomorphism of `G_f` keeping the components on `S` and
  replacing the others by `1`.
* `TauCeti.finiteAdelicUnitaryGroup.cutComplPair E ι w`: the cut along the complement of
  `{w, conj w}`, which removes the components at `w` and `conj w`.
* `TauCeti.adelicUnitaryGroup.cut E s S hS`: the same on the adelic group `G(s)`, replacing the
  archimedean components by `1` too (`TauCeti.adelicUnitaryGroup.cut_apply`,
  `TauCeti.adelicUnitaryGroup.infinitePart_cut`, `TauCeti.adelicUnitaryGroup.finitePart_cut`).
* `TauCeti.finiteAdelicUnitaryGroup.IsLocalRetraction a r S`: predicate bundling a section
  `a : H →* G_f` supported on `S ∪ conj S` and a left inverse `r : G_f →* H` with kernel
  `supportedOn (S ∪ conj S)ᶜ`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.exists_mem_supportedOn_mulVec_eq`: for `u` vanishing outside
  a set `S` of places and `c + conj c = conj c * c * (u* u)`, the quasi-reflection
  `z ↦ z - c (u* z) u`, a unitary transvection (`Matrix.unitaryGroupOf.unitaryTransvection`), is
  an element of `G_f` supported on `S`.
* `TauCeti.finiteAdelicUnitaryGroup.proj_cut`: the components of a cut.
* `TauCeti.finiteAdelicUnitaryGroup.range_cut`, `TauCeti.finiteAdelicUnitaryGroup.ker_cut`: the
  cut along `S` has image the elements supported on `S` and kernel the elements trivial on `S`;
  `TauCeti.finiteAdelicUnitaryGroup.continuous_cut`: it is continuous, and so is the cut on `G(s)`
  (`TauCeti.adelicUnitaryGroup.continuous_cut`).
* `TauCeti.finiteAdelicUnitaryGroup.ker_proj_eq_supportedOn_compl_pair`: the kernel of
  `proj E ι w` is `supportedOn E ι ({w, conj w}ᶜ)`; hence by
  `TauCeti.finiteAdelicUnitaryGroup.cutComplPair_eq_self_iff` an element is its own cut along
  `{w, conj w}ᶜ` exactly when its component at `w` is `1`.
* `TauCeti.finiteAdelicUnitaryGroup.IsLocalRetraction.comp_eq_cut`,
  `TauCeti.finiteAdelicUnitaryGroup.IsLocalRetraction.of_comp_eq_cut`,
  `TauCeti.finiteAdelicUnitaryGroup.IsLocalRetraction.range_eq_supportedOn`: a section/retraction
  pair `(a, r)` with `r ∘ a = id` is a local retraction at `S` iff `a ∘ r` is the canonical cut
  along `S ∪ conj S`, in which case `a` has image `supportedOn (S ∪ conj S)`.
* `TauCeti.adelicUnitaryGroup.apply_ofFinite_mul_eq`: a function on `G(s)` right invariant under
  the finite points supported on `S` is left invariant under them, since `G(s)` normalizes them.
* `TauCeti.adelicUnitaryGroup.apply_mul_ofFinite_eq_of_mem_integralAdelicUnitaryGroup`: a function
  on `G(s)` right invariant under the elements of `K₀` supported on a conjugation-stable set `S` and
  under those trivial on `S` is right invariant under `K₀`.
* `TauCeti.finiteAdelicUnitaryGroup.cut_mul_cut_compl`: `g` is the product of its cuts along `S`
  and along the complement of `S`.
* `TauCeti.finiteAdelicUnitaryGroup.mul_cut_eq_cut_mul_of_cut_eq`,
  `TauCeti.adelicUnitaryGroup.mul_cut_eq_cut_mul_of_cut_eq`: if `h` and `g` have the same cut along
  `S` and `g y = z g`, then `h · cut_S(y) = cut_S(z) · h`.
* `TauCeti.finiteAdelicUnitaryGroup.cutGL_indicatorOne_eq_self_of_mem_supportedOn`: an element
  supported on any set `T` of places, stable under conjugation or not, is its own cut along the
  indicator of `T` in `GL_n(𝔸_f)`.
* `TauCeti.finiteAdelicUnitaryGroup.det_cutGL_mem_integralUnits`: for `g ∈ K₀`, the determinant
  of the cut of `g` along an idempotent finite adele, such as the indicator of a set of places, is
  an everywhere-integral unit.
* `TauCeti.finiteAdelicUnitaryGroup.star_cutGL_preimage_conjPlace` and
  `TauCeti.finiteAdelicUnitaryGroup.star_det_cutGL_preimage_conjPlace`: for `g ∈ G_f`, the
  conjugate transpose of the cut of `g` along `conj S` is the inverse of the cut along `S`, and
  the conjugate of its determinant is the inverse of that determinant.
* `TauCeti.finiteAdelicUnitaryGroup.exists_supportedOn_mul_eq`: for every set `S` of finite
  places, every `g ∈ G_f` is a product `a * b` with `a` supported on `S ∪ conj S` and `b` trivial
  there, with `a, b ∈ K₀` when `g ∈ K₀`.
* `TauCeti.finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_forall_mem_range`: the
  cut of `g` along `S` lies in `K₀` exactly when `g_w ∈ GL_n(𝒪_w)` at every place `w ∈ S`.
* `TauCeti.finiteAdelicUnitaryGroup.ext_proj_of_mem_supportedOn_iUnion_pair`: an element supported
  on `⋃ᵢ {wᵢ, conj wᵢ}` is determined by its components at the `wᵢ`, and by
`TauCeti.finiteAdelicUnitaryGroup.mem_integralAdelicUnitaryGroup_iff_of_mem_supportedOn_iUnion_pair`
  it lies in `K₀` exactly when its component at every `wᵢ` lies in `GL_n(𝒪_{wᵢ})`.
* `TauCeti.finiteAdelicUnitaryGroup.eventually_proj_mem_range`: `g_w ∈ GL_n(𝒪_w)` for all but
  finitely many finite places `w`; `eventually_forall_mem_proj_mem_range` is the statement for all
  elements of a compact set at once.
* `TauCeti.finiteAdelicUnitaryGroup.exists_finset_forall_cut_mem_integralAdelicUnitaryGroup`: the
  cuts of `g` along the conjugation-stable sets disjoint from some finite set of places lie in `K₀`.
* `TauCeti.finiteAdelicUnitaryGroup.eq_top_of_integralAdelicUnitaryGroup_le`: a subgroup of `G_f`
  containing `K₀` and the elements supported on `{w, conj w}` for every finite place `w` is all
  of `G_f`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_finset_inter_supportedOn_compl_subset`: on a compact
  subset of `G_f`, every neighbourhood of `1` contains the elements trivial on some finite set of
  places.
* `TauCeti.finiteAdelicUnitaryGroup.exists_finset_inf_supportedOn_compl_le_and_forall_iff`: an
  open subgroup `H` of `G_f` contains the elements of `K₀` trivial on a finite set `S` of places
  chosen so that `H` contains the elements of `K₀` supported on `{w, conj w}` exactly when `w` and
  `conj w` lie outside `S`.
* `TauCeti.finiteAdelicUnitaryGroup.eventually_inf_supportedOn_le`: an open subgroup of `G_f`
  contains the elements of `K₀` supported on `{w, conj w}` for almost all finite places `w`.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  Chapter 5.

## Attribution

`TauCeti.finiteAdelicUnitaryGroup.eventually_forall_mem_proj_mem_range` is adapted from
`New.eventually_mem_spanOn_atPlace_mem_localIntGL` in
`src/Lib/Adelic/TraceFormula/CuspidalComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).

The statements on supports, `TauCeti.finiteAdelicUnitaryGroup.exists_supportedOn_mul_eq` and
`TauCeti.finiteAdelicUnitaryGroup.eq_top_of_integralAdelicUnitaryGroup_le`, are those of
`New.Gf.exists_supportedOn_mul_trivialOn` and `New.Gf.mem_of_stdLevel_le_of_supportedOn_le` in
the file `src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The statements
on open subgroups,
`TauCeti.finiteAdelicUnitaryGroup.exists_finset_inf_supportedOn_compl_le_and_forall_iff` and
`TauCeti.finiteAdelicUnitaryGroup.eventually_inf_supportedOn_le`, follow
`New.exists_inf_trivialOn_le` and `New.eventually_maxCompactAt_le` in the file
`src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of grh-lean, proved by compactness of `K₀`
and a minimal choice of `S`. The formalization here is independent of that code.
The quasi-reflection `TauCeti.finiteAdelicUnitaryGroup.exists_mem_supportedOn_mulVec_eq` follows
`New.SiegelWeil.exists_quasiReflection` in `src/Lib/SiegelWeil/NeighbourLattices.lean` of
grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`); here it is obtained as a unitary
transvection.

`TauCeti.finiteAdelicUnitaryGroup.ker_proj_eq_supportedOn_compl_pair` is adapted from
`New.isLocalRetraction_ofSplitPlace`, and `TauCeti.finiteAdelicUnitaryGroup.IsLocalRetraction`
(together with `comp_eq_cut`, `of_comp_eq_cut`, and `range_eq_supportedOn`) is adapted from the
local-retraction predicate in `src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

`TauCeti.finiteAdelicUnitaryGroup.mem_integralAdelicUnitaryGroup_iff_of_mem_supportedOn_iUnion_pair`
and `TauCeti.finiteAdelicUnitaryGroup.ext_proj_of_mem_supportedOn_iUnion_pair` are adapted from
Tau Ceti PR #50096 by sqrt-of-2. Adapted from grh-lean (https://github.com/lsernau/grh-lean at
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
file `src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean`, declarations
`New.Gf.mem_stdLevel_iff_of_supportedOn` and `New.Gf.eq_of_supportedOn`.

`TauCeti.adelicUnitaryGroup.cut` is adapted from `New.Exchange.closurePart` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from grh-lean), which keeps the components on `S ∪ conj S`; here it is the composite of
`finitePart`, the cut of `G_f` and `ofFinite`, for `S` stable under conjugation.

`TauCeti.adelicUnitaryGroup.mul_cut_eq_cut_mul_of_cut_eq` is adapted from the step `h_comm` of
`New.Exchange.centreCoeff_mul_radicalCentre` in the same file of
leanprover-community/riemann-hypothesis, where it is shown place by place.

`TauCeti.adelicUnitaryGroup.apply_ofFinite_mul_eq` is adapted from the step `h_agree` of
`New.Exchange.IsAutFunction.apply_eq_apply_one` in
`src/Lib/SiegelWeil/Formula/StrongApproximation.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing Topology

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-! ### Supports -/

variable (E ι) in
/-- The subgroup of the elements of `G_f` **supported on** a set `S` of finite places: those whose
component `g_w` is `1` at every finite place `w ∉ S`. The elements supported on the complement of
`S` are those trivial on `S`. -/
def supportedOn (S : Set (HeightOneSpectrum (𝓞 E))) : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  MonoidHom.kerOn (proj E ι) Sᶜ

/-- `g` is supported on `S` exactly when `g_w = 1` at every finite place `w ∉ S`. -/
@[simp low]
theorem mem_supportedOn_iff {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ supportedOn E ι S ↔ ∀ w ∉ S, proj E ι w g = 1 :=
  MonoidHom.mem_kerOn

/-- A scalar matrix is supported on any set outside which its idele is trivial. -/
theorem scalar_mem_supportedOn {g : finiteAdelicUnitaryGroup E ι} {z : (𝔸ᶠ[E])ˣ}
    (hg : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hs : ∀ v ∉ S, FiniteAdeleRing.unitsProj E v z = 1) : g ∈ supportedOn E ι S :=
  mem_supportedOn_iff.2 fun v hv ↦ by rw [proj_eq_scalar hg, hs v hv, map_one]

/-- Being supported on a set of places is inherited by larger sets. -/
theorem supportedOn_mono : Monotone (supportedOn E ι) := fun _ _ hST ↦
  MonoidHom.kerOn_anti (proj E ι) (Set.compl_subset_compl.2 hST)

/-- Finite adelic unitary elements with disjoint supports commute. -/
theorem commute_of_mem_supportedOn_of_disjoint {S T : Set (HeightOneSpectrum (𝓞 E))}
    {g h : finiteAdelicUnitaryGroup E ι} (hST : Disjoint S T)
    (hg : g ∈ supportedOn E ι S) (hh : h ∈ supportedOn E ι T) : Commute g h := by
  refine ext_proj fun p ↦ ?_
  rw [map_mul, map_mul]
  by_cases hp : p ∈ S
  · rw [mem_supportedOn_iff.mp hh p (Set.disjoint_left.mp hST hp), mul_one, one_mul]
  · rw [mem_supportedOn_iff.mp hg p hp, one_mul, mul_one]

/-- Every element is supported on the set of all finite places. -/
@[simp]
theorem supportedOn_univ : supportedOn E ι Set.univ = ⊤ := by
  rw [supportedOn, Set.compl_univ, MonoidHom.kerOn_empty]

/-- Only `1` is supported on the empty set of places. -/
@[simp]
theorem supportedOn_empty : supportedOn E ι ∅ = ⊥ :=
  eq_bot_iff.2 fun _ hg ↦ Subgroup.mem_bot.2 <| ext_proj fun w ↦ by
    rw [mem_supportedOn_iff.1 hg w (Set.notMem_empty w), map_one]

/-- An element supported on `S` and on `T` is supported on `S ∩ T`. -/
theorem supportedOn_inter (S T : Set (HeightOneSpectrum (𝓞 E))) :
    supportedOn E ι (S ∩ T) = supportedOn E ι S ⊓ supportedOn E ι T := by
  rw [supportedOn, supportedOn, supportedOn, Set.compl_inter, MonoidHom.kerOn_union]

/-- **Quasi-reflections.** Let `u` be a vector of finite adeles vanishing at the places outside
a set `S`, and let `c` satisfy `c + conj c = conj c * c * (u* u)`. Then the map
`z ↦ z - c (u* z) u` is given by an element of `G_f` supported on `S`, the unitary transvection
`Matrix.unitaryGroupOf.unitaryTransvection` along `u` with parameter `-c`. -/
theorem exists_mem_supportedOn_mulVec_eq {S : Set (HeightOneSpectrum (𝓞 E))} {u : ι → 𝔸ᶠ[E]}
    (hu : ∀ v ∉ S, ∀ i, u i v = 0) {c : 𝔸ᶠ[E]} (hc : c + star c = star c * c * (star u ⬝ᵥ u)) :
    ∃ ρ ∈ supportedOn E ι S, ∀ z : ι → 𝔸ᶠ[E],
      ((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z = z - (c * (star u ⬝ᵥ z)) • u := by
  -- The unitary transvection `x ↦ x + a (u* x) u` with `a = -c`, which is admissible.
  have ha : -c + star (-c) + -c * star (-c) * (star u ⬝ᵥ (1 : Matrix ι ι 𝔸ᶠ[E]) *ᵥ u) = 0 := by
    rw [one_mulVec, star_neg]
    linear_combination -hc
  set τ := unitaryGroupOf.unitaryTransvection isHermitian_one u (-c) ha
  have hτz (z : ι → 𝔸ᶠ[E]) :
      ((τ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z = z - (c * (star u ⬝ᵥ z)) • u := by
    rw [unitaryGroupOf.unitaryTransvection_mulVec, one_mulVec, neg_mul, neg_smul,
      sub_eq_add_neg]
  have hτ : (τ : GL ι 𝔸ᶠ[E]) ∈ finiteAdelicUnitaryGroup E ι :=
    (unitaryGroupOf_one (n := ι) (R := 𝔸ᶠ[E])).le τ.prop
  refine ⟨⟨τ, hτ⟩, mem_supportedOn_iff.2 fun v hv ↦ Units.ext (Matrix.ext fun i j ↦ ?_), hτz⟩
  have hij : ((τ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j =
      ((Pi.single j 1 : ι → 𝔸ᶠ[E]) - (c * (star u ⬝ᵥ Pi.single j 1)) • u) i := by
    rw [← hτz, mulVec_single_one, col_apply]
  rw [proj_apply, hij, Pi.sub_apply, FiniteAdeleRing.sub_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [hu v hv i]
  · simp [hu v hv i, hij]

/-- An element of `G_f` supported on a set `T` of finite places, not necessarily stable under
conjugation, is its own cut along the indicator `e_T` of `T`. -/
theorem cutGL_indicatorOne_eq_self_of_mem_supportedOn {T : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ supportedOn E ι T) :
    (FiniteAdeleRing.isIdempotentElem_indicatorOne T).cutGL (g : GL ι 𝔸ᶠ[E]) = g := by
  refine Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext E fun v ↦ ?_
  rw [IsIdempotentElem.val_cutGL]
  by_cases hv : v ∈ T
  · simp [FiniteAdeleRing.indicatorOne_apply_of_mem hv,
      FiniteAdeleRing.indicatorOne_apply_of_notMem (Set.notMem_compl_iff.2 hv)]
  · have hgv := congrArg (fun g : GL ι (v.adicCompletion E) ↦ g.val i j)
      (mem_supportedOn_iff.1 hg v hv)
    simp only [proj_apply, Units.val_one] at hgv
    simp [FiniteAdeleRing.indicatorOne_apply_of_notMem hv,
      FiniteAdeleRing.indicatorOne_apply_of_mem (Set.mem_compl hv), hgv, Matrix.one_apply,
      apply_ite (fun a : 𝔸ᶠ[E] ↦ a v)]

/-- For an element `g` of `G_f` supported on `T` and a set `S` disjoint from `T`, the cut of `g`
along the indicator `e_S` of `S` is `1`. -/
theorem cutGL_indicatorOne_eq_one_of_mem_supportedOn {S T : Set (HeightOneSpectrum (𝓞 E))}
    (hST : Disjoint S T) {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ supportedOn E ι T) :
    (FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL (g : GL ι 𝔸ᶠ[E]) = 1 := by
  rw [← cutGL_indicatorOne_eq_self_of_mem_supportedOn hg]
  ext : 1
  simp only [IsIdempotentElem.cutGL_cutGL, IsIdempotentElem.val_cutGL,
    FiniteAdeleRing.indicatorOne_mul_indicatorOne_of_disjoint hST, zero_smul, sub_zero, one_smul,
    zero_add, Units.val_one]

/-- For `g ∈ G_f`, `(g_{conj S})* = g_S⁻¹`, where `g_S` is the matrix equal to `g` at the places
of `S` and to `1` elsewhere and `h*` is the conjugate transpose of `h`. -/
theorem star_cutGL_preimage_conjPlace (S : Set (HeightOneSpectrum (𝓞 E)))
    (g : finiteAdelicUnitaryGroup E ι) :
    star ((FiniteAdeleRing.isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL
      (g : GL ι 𝔸ᶠ[E])) =
      ((FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL (g : GL ι 𝔸ᶠ[E]))⁻¹ := by
  rw [IsIdempotentElem.star_cutGL_of_mem_unitarySubgroup _ g.property]
  congr 1
  ext : 1
  rw [IsIdempotentElem.val_cutGL, IsIdempotentElem.val_cutGL, FiniteAdeleRing.star_indicatorOne,
    Function.Involutive.preimage conjPlace_conjPlace S]

/-- For `g ∈ G_f`, `conj (det g_{conj S}) = (det g_S)⁻¹`, where `g_S` is the matrix equal to `g` at
the places of `S` and to `1` elsewhere. -/
theorem star_det_cutGL_preimage_conjPlace
    (S : Set (HeightOneSpectrum (𝓞 E))) (g : finiteAdelicUnitaryGroup E ι) :
    star (GeneralLinearGroup.det
        ((FiniteAdeleRing.isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL
          (g : GL ι 𝔸ᶠ[E]))) =
      (GeneralLinearGroup.det
        ((FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL (g : GL ι 𝔸ᶠ[E])))⁻¹ := by
  rw [← map_inv, ← star_cutGL_preimage_conjPlace, GeneralLinearGroup.det_star]

/-- For `g ∈ K₀`, the determinant of the cut of `g` along an idempotent finite adele `e`, such as
the indicator `e_S` of a set `S` of finite places, is an everywhere-integral finite idele. -/
theorem det_cutGL_mem_integralUnits {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ integralAdelicUnitaryGroup E ι) {e : 𝔸ᶠ[E]} (he : IsIdempotentElem e) :
    GeneralLinearGroup.det (he.cutGL (g : GL ι 𝔸ᶠ[E])) ∈ FiniteAdeleRing.integralUnits (𝓞 E) E :=
  he.det_cutGL_mem_integralUnits (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hg)

/-! ### Cutting along a set of places stable under conjugation -/

/-- Cutting an element of `G_f` along the indicator of a set stable under conjugation stays in
`G_f`. -/
private theorem cutGL_mem {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) :
    (FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL (g : GL ι 𝔸ᶠ[E]) ∈
      finiteAdelicUnitaryGroup E ι := by
  have hstar : star (FiniteAdeleRing.indicatorOne (K := E) S) = FiniteAdeleRing.indicatorOne S := by
    rw [FiniteAdeleRing.star_indicatorOne, hS]
  -- `G_f` is the unitary group of the identity form, which cuts along self-adjoint idempotents
  -- preserve.
  exact (unitaryGroupOf_one (n := ι) (R := 𝔸ᶠ[E])).le <|
    (FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL_mem_unitaryGroupOf hstar <|
      (unitaryGroupOf_one (n := ι) (R := 𝔸ᶠ[E])).ge g.property

variable (E ι) in
/-- The **cut** of `g ∈ G_f` along a set `S` of finite places stable under conjugation: the
element with component `g_w` at the places `w ∈ S` and `1` elsewhere (`proj_cut`). It is
`e_S • g + (1 - e_S) • 1` for the indicator `e_S` of `S`. -/
def cut (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) :
    finiteAdelicUnitaryGroup E ι →* finiteAdelicUnitaryGroup E ι :=
  ((FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL.comp
    (finiteAdelicUnitaryGroup E ι).subtype).codRestrict _ (cutGL_mem hS)

/-- As an element of `GL_n(𝔸_f)`, the cut of `g` along `S` is the cut of `g` along the indicator
`e_S` of `S`. -/
theorem coe_cut (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) :
    (cut E ι S hS g : GL ι 𝔸ᶠ[E]) =
      (FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL (g : GL ι 𝔸ᶠ[E]) := by
  rfl

/-- The underlying matrix of the cut of `g` along `S` is `e_S • g + (1 - e_S) • 1`. -/
theorem val_cut (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) :
    ((cut E ι S hS g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      FiniteAdeleRing.indicatorOne (K := E) S • (g : GL ι 𝔸ᶠ[E]).val +
        (1 - FiniteAdeleRing.indicatorOne (K := E) S) • 1 :=
  IsIdempotentElem.val_cutGL _ _

/-- Cutting along `S` is continuous. -/
@[fun_prop]
theorem continuous_cut (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) :
    Continuous (cut E ι S hS) :=
  ((FiniteAdeleRing.isIdempotentElem_indicatorOne S).continuous_cutGL.comp
    continuous_subtypeVal).subtype_mk _

open Classical in
/-- **Components of a cut.** The component of the cut of `g` along `S` at a finite place `w` is
`g_w` if `w ∈ S` and `1` otherwise. -/
theorem proj_cut (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) (w : HeightOneSpectrum (𝓞 E)) :
    proj E ι w (cut E ι S hS g) = if w ∈ S then proj E ι w g else 1 := by
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  rw [proj_apply, val_cut]
  by_cases hw : w ∈ S <;> simp [hw, Matrix.one_apply, apply_ite (fun a : 𝔸ᶠ[E] ↦ a w)]

/-- At a place of `S`, the cut of `g` along `S` has the component of `g`. -/
@[simp]
theorem proj_cut_of_mem {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ S) :
    proj E ι w (cut E ι S hS g) = proj E ι w g := by
  classical
  rw [proj_cut, ite_eq_left hw]

/-- Away from `S`, the cut of `g` along `S` has component `1`. -/
@[simp]
theorem proj_cut_of_notMem {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ S) :
    proj E ι w (cut E ι S hS g) = 1 := by
  classical
  rw [proj_cut, ite_eq_right hw]

/-- The cut of `g` along `S` is supported on `S`. -/
@[simp]
theorem cut_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) : cut E ι S hS g ∈ supportedOn E ι S :=
  mem_supportedOn_iff.2 fun _ hw ↦ proj_cut_of_notMem hS g hw

/-- Cutting an element supported on `T` along `S` restricts its support to `S ∩ T`. -/
theorem cut_mem_supportedOn_inter {S T : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι T) : cut E ι S hS g ∈ supportedOn E ι (S ∩ T) := by
  rw [supportedOn_inter]
  refine ⟨cut_mem_supportedOn hS g, mem_supportedOn_iff.2 fun w hw ↦ ?_⟩
  by_cases hwS : w ∈ S
  · rw [proj_cut_of_mem hS g hwS, mem_supportedOn_iff.1 hg w hw]
  · exact proj_cut_of_notMem hS g hwS

/-- Cutting along `S` fixes exactly the elements supported on `S`. -/
@[simp]
theorem cut_eq_self_iff {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    {g : finiteAdelicUnitaryGroup E ι} : cut E ι S hS g = g ↔ g ∈ supportedOn E ι S :=
  ⟨fun h ↦ h ▸ cut_mem_supportedOn hS g,
    fun hg ↦ Subtype.ext (cutGL_indicatorOne_eq_self_of_mem_supportedOn hg)⟩

/-- The image of cutting along `S` is the subgroup of elements supported on `S`. -/
@[simp]
theorem range_cut {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) :
    (cut E ι S hS).range = supportedOn E ι S :=
  le_antisymm (by rintro _ ⟨g, rfl⟩; exact cut_mem_supportedOn hS g)
    fun _ hg ↦ ⟨_, (cut_eq_self_iff hS).2 hg⟩

/-- The kernel of cutting along `S` is the subgroup of elements trivial on `S`, that is supported
on the complement of `S`. -/
@[simp]
theorem ker_cut {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) :
    (cut E ι S hS).ker = supportedOn E ι Sᶜ := by
  ext g
  rw [MonoidHom.mem_ker, mem_supportedOn_iff]
  refine ⟨fun h w hw ↦ ?_, fun h ↦ ext_proj fun w ↦ ?_⟩
  · rw [← proj_cut_of_mem hS g (Set.notMem_compl_iff.1 hw), h, map_one]
  · by_cases hw : w ∈ S
    · rw [proj_cut_of_mem hS g hw, h w (Set.notMem_compl_iff.2 hw), map_one]
    · rw [proj_cut_of_notMem hS g hw, map_one]

/-- The kernel of `proj E ι w` consists of the elements of `G_f` supported off
`{w, w.conjPlace}`. -/
theorem ker_proj_eq_supportedOn_compl_pair (w : HeightOneSpectrum (𝓞 E)) :
    (proj E ι w).ker = supportedOn E ι ({w, w.conjPlace}ᶜ) := by
  ext g
  simp only [MonoidHom.mem_ker, mem_supportedOn_iff, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_not]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ h w (Or.inl rfl)⟩
  rcases hv with rfl | rfl
  · exact h
  · exact (proj_conjPlace_eq_one_iff g w).mpr h

variable (E ι) in
/-- The part of `g ∈ G_f` off the pair `{w, conj w}`: its cut along the complement. -/
abbrev cutComplPair (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup E ι →* finiteAdelicUnitaryGroup E ι :=
  cut E ι ({w, w.conjPlace}ᶜ) (preimage_conjPlace_compl_pair w)

/-- A point is its own part off `{w, conj w}` exactly when its component at `w` is `1`. -/
theorem cutComplPair_eq_self_iff {w : HeightOneSpectrum (𝓞 E)} {g : finiteAdelicUnitaryGroup E ι} :
    cutComplPair E ι w g = g ↔ proj E ι w g = 1 := by
  rw [cut_eq_self_iff, ← ker_proj_eq_supportedOn_compl_pair, MonoidHom.mem_ker]

/-- The part off `{w, conj w}` of a point supported on `{w, conj w}` is `1`. -/
theorem cutComplPair_eq_one_of_mem_supportedOn {w : HeightOneSpectrum (𝓞 E)}
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ supportedOn E ι {w, w.conjPlace}) :
    cutComplPair E ι w g = 1 := by
  rwa [← MonoidHom.mem_ker, ker_cut, compl_compl]

/-- Cutting along the set of all finite places is the identity. -/
@[simp]
theorem cut_univ (h : conjPlace ⁻¹' (Set.univ : Set (HeightOneSpectrum (𝓞 E))) = Set.univ) :
    cut E ι Set.univ h = MonoidHom.id _ :=
  MonoidHom.ext fun g ↦ ext_proj fun _ ↦ proj_cut_of_mem h g (Set.mem_univ _)

/-- Cutting along the empty set of places is trivial. -/
@[simp]
theorem cut_empty (h : conjPlace ⁻¹' (∅ : Set (HeightOneSpectrum (𝓞 E))) = ∅) :
    cut E ι ∅ h = 1 :=
  MonoidHom.ext fun g ↦ ext_proj fun w ↦ by
    rw [proj_cut_of_notMem h g (Set.notMem_empty w), one_apply, map_one]

/-- Cutting along `T` and then along `S` is cutting along `S ∩ T`. -/
@[simp]
theorem cut_cut {S T : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (hT : conjPlace ⁻¹' T = T) (g : finiteAdelicUnitaryGroup E ι) :
    cut E ι S hS (cut E ι T hT g) =
      cut E ι (S ∩ T) (by rw [Set.preimage_inter, hS, hT]) g := by
  refine Subtype.ext ?_
  simp only [coe_cut, IsIdempotentElem.cutGL_cutGL, FiniteAdeleRing.indicatorOne_mul_indicatorOne]

/-- **Decomposition along a set of places.** An element of `G_f` is the product of its cuts along
a set `S` of finite places stable under conjugation and along the complement of `S`. -/
@[simp]
theorem cut_mul_cut_compl {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) :
    cut E ι S hS g * cut E ι Sᶜ (by rw [Set.preimage_compl, hS]) g = g := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, coe_cut, ← FiniteAdeleRing.one_sub_indicatorOne,
    IsIdempotentElem.cutGL_mul_cutGL_one_sub]

/-- The complementary cut followed by the cut along `S` also gives the original element. -/
@[simp]
theorem cut_compl_mul_cut {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E ι) :
    cut E ι Sᶜ (by rw [Set.preimage_compl, hS]) g * cut E ι S hS g = g :=
  (commute_of_mem_supportedOn_of_disjoint disjoint_compl_left (cut_mem_supportedOn _ g)
    (cut_mem_supportedOn hS g)).eq.trans (cut_mul_cut_compl hS g)

/-- **Moving a cut past a point with the same cut.** If `h` and `g` in `G_f` have the same cut
along a conjugation-stable set `S` of finite places and `g y = z g`, then
`h · cut_S(y) = cut_S(z) · h`. -/
theorem mul_cut_eq_cut_mul_of_cut_eq {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) {g h y z : finiteAdelicUnitaryGroup E ι}
    (hgh : cut E ι S hS h = cut E ι S hS g) (hyz : g * y = z * g) :
    h * cut E ι S hS y = cut E ι S hS z * h := by
  have he := FiniteAdeleRing.isIdempotentElem_indicatorOne (R := 𝓞 E) (K := E) S
  have hmat (x : finiteAdelicUnitaryGroup E ι) :
      ((cut E ι S hS x : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
        he.cut ((x : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) := by
    rw [val_cut, he.cut_apply]
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, hmat]
  refine he.mul_cut_eq_cut_mul_of_cut_eq (g := ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]))
    (by rw [← hmat, ← hmat, hgh]) ?_
  simpa only [Subgroup.coe_mul, Units.val_mul] using
    congrArg (fun x : finiteAdelicUnitaryGroup E ι ↦ ((x : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) hyz

/-! ### Cuts and the integral subgroup `K₀` -/

/-- The cut of `g` along `S` lies in `K₀` exactly when the entries of `g` are integral at every
place of `S`. -/
theorem cut_mem_integralAdelicUnitaryGroup_iff {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) {g : finiteAdelicUnitaryGroup E ι} :
    cut E ι S hS g ∈ integralAdelicUnitaryGroup E ι ↔
      ∀ w ∈ S, ∀ i j, ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j w ∈ w.adicCompletionIntegers E := by
  simp_rw [mem_integralAdelicUnitaryGroup_iff, FiniteAdeleRing.mem_integralAdeles, val_cut]
  refine ⟨fun h w hw i j ↦ by simpa [hw] using h i j w, fun h i j w ↦ ?_⟩
  by_cases hw : w ∈ S
  · simpa [hw] using h w hw i j
  · by_cases hij : i = j <;> simp [hw, hij, zero_mem, one_mem]

/-- **Integrality of a cut, place by place.** The cut of `g` along `S` lies in `K₀` exactly when
the component `g_w` lies in the image `GL_n(𝒪_w)` of the general linear group over the local
integers at every place `w ∈ S`. -/
theorem cut_mem_integralAdelicUnitaryGroup_iff_forall_mem_range
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    {g : finiteAdelicUnitaryGroup E ι} :
    cut E ι S hS g ∈ integralAdelicUnitaryGroup E ι ↔ ∀ w ∈ S, proj E ι w g ∈
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  rw [mem_integralAdelicUnitaryGroup_iff_forall_place]
  refine ⟨fun h w hw ↦ proj_cut_of_mem hS g hw ▸ h w, fun h w ↦ ?_⟩
  by_cases hw : w ∈ S
  · exact (proj_cut_of_mem hS g hw).symm ▸ h w hw
  · exact (proj_cut_of_notMem hS g hw).symm ▸ one_mem _

/-- The cut of an element of `K₀` lies in `K₀`. -/
theorem cut_mem_integralAdelicUnitaryGroup {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ integralAdelicUnitaryGroup E ι) : cut E ι S hS g ∈ integralAdelicUnitaryGroup E ι :=
  (cut_mem_integralAdelicUnitaryGroup_iff hS).2 fun w _ i j ↦
    FiniteAdeleRing.mem_integralAdeles.1 (mem_integralAdelicUnitaryGroup_iff.1 hg i j) w

/-- **Decomposition along a set of places**, for an arbitrary set `S` of finite places: every
`g ∈ G_f` is a product `a * b` with `a` supported on `S ∪ conj S` and `b` trivial there, and
`a, b ∈ K₀` when `g ∈ K₀`. -/
theorem exists_supportedOn_mul_eq (S : Set (HeightOneSpectrum (𝓞 E)))
    (g : finiteAdelicUnitaryGroup E ι) :
    ∃ a ∈ supportedOn E ι (S ∪ conjPlace ⁻¹' S), ∃ b ∈ supportedOn E ι (S ∪ conjPlace ⁻¹' S)ᶜ,
      a * b = g ∧ (g ∈ integralAdelicUnitaryGroup E ι →
        a ∈ integralAdelicUnitaryGroup E ι ∧ b ∈ integralAdelicUnitaryGroup E ι) := by
  have hS := Function.Involutive.preimage_union_preimage conjPlace_conjPlace S
  exact ⟨_, cut_mem_supportedOn hS g, _, cut_mem_supportedOn _ g, cut_mul_cut_compl hS g,
    fun hg ↦ ⟨cut_mem_integralAdelicUnitaryGroup hS hg, cut_mem_integralAdelicUnitaryGroup _ hg⟩⟩

/-! ### Elements supported on a union of conjugate pairs -/

section Pairs

variable {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}

/-- **An element supported on `⋃ᵢ {wᵢ, conj wᵢ}` is determined by its components at the
`wᵢ`.** -/
theorem ext_proj_of_mem_supportedOn_iUnion_pair {g h : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}))
    (hh : h ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}))
    (hgh : ∀ i, proj E ι (w i) g = proj E ι (w i) h) : g = h := by
  refine ext_proj fun u ↦ ?_
  by_cases hu : u ∈ ⋃ i, ({w i, (w i).conjPlace} : Set (HeightOneSpectrum (𝓞 E)))
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact hgh i
    · rw [proj_conjPlace, proj_conjPlace, hgh i]
  · rw [mem_supportedOn_iff.mp hg u hu, mem_supportedOn_iff.mp hh u hu]

/-- **Integrality on a union of conjugate pairs.** An element supported on `⋃ᵢ {wᵢ, conj wᵢ}`
lies in `K₀` exactly when its component at every `wᵢ` lies in `GL_n(𝒪_{wᵢ})`. The family of places
may be infinite, have repetitions or contain non-split places. -/
theorem mem_integralAdelicUnitaryGroup_iff_of_mem_supportedOn_iUnion_pair
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace})) :
    g ∈ integralAdelicUnitaryGroup E ι ↔ ∀ i, proj E ι (w i) g ∈
      (GeneralLinearGroup.map (n := ι) ((w i).adicCompletionIntegers E).subtype).range := by
  have hS : conjPlace ⁻¹' (⋃ i, {w i, (w i).conjPlace}) = ⋃ i, {w i, (w i).conjPlace} := by
    simp only [Set.preimage_iUnion, preimage_conjPlace_pair]
  conv_lhs => rw [← (cut_eq_self_iff hS).2 hg]
  simp only [cut_mem_integralAdelicUnitaryGroup_iff_forall_mem_range, Set.forall_mem_iUnion,
    Set.forall_mem_insert, Set.forall_mem_singleton, proj_conjPlace_mem_range_iff, and_self]

end Pairs

/-! ### Almost all components are integral, and local generation -/

/-- **The elements of a compact set are integral at almost all places**: for a compact subset `C` of
`G_f` and all but finitely many finite places `w`, the component `g_w` of every `g ∈ C` lies in
`GL_n(𝒪_w)`. This is the case of `G_f` of
`IsDedekindDomain.FiniteAdeleRing.eventually_forall_mem_map_proj_mem_range`. -/
theorem eventually_forall_mem_proj_mem_range {C : Set (finiteAdelicUnitaryGroup E ι)}
    (hC : IsCompact C) :
    ∀ᶠ w in Filter.cofinite, ∀ g ∈ C, proj E ι w g ∈
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  filter_upwards [FiniteAdeleRing.eventually_forall_mem_map_proj_mem_range
    (hC.image continuous_subtypeVal)] with w h g hg
  convert h g ⟨g, hg, rfl⟩ using 1
  exact GeneralLinearGroup.ext fun i j ↦ by simp

/-- **Almost all components are integral**: for `g ∈ G_f`, the component `g_w` lies in
`GL_n(𝒪_w)` at all but finitely many finite places `w`. -/
theorem eventually_proj_mem_range (g : finiteAdelicUnitaryGroup E ι) :
    ∀ᶠ w in Filter.cofinite, proj E ι w g ∈
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range :=
  (eventually_forall_mem_proj_mem_range isCompact_singleton).mono fun _ h ↦ h g rfl

/-- **Cuts away from finitely many places are integral.** For `g ∈ G_f` there is a finite set `T` of
finite places such that the cut of `g` along every conjugation-stable set of places disjoint from
`T` lies in `K₀`. -/
theorem exists_finset_forall_cut_mem_integralAdelicUnitaryGroup
    (g : finiteAdelicUnitaryGroup E ι) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 E)), ∀ (S : Set (HeightOneSpectrum (𝓞 E)))
      (hS : conjPlace ⁻¹' S = S), Disjoint S T →
        cut E ι S hS g ∈ integralAdelicUnitaryGroup E ι := by
  have hT := Filter.eventually_cofinite.1 (eventually_proj_mem_range g)
  refine ⟨hT.toFinset, fun S hS hST ↦
    (cut_mem_integralAdelicUnitaryGroup_iff_forall_mem_range hS).2 fun w hw ↦ ?_⟩
  by_contra h
  exact Set.disjoint_left.1 hST hw (Finset.mem_coe.2 (hT.mem_toFinset.2 h))

/-- The elements supported on `F ∪ conj F`, for a finite set `F` of places, lie in every subgroup
containing the elements supported on `{w, conj w}` for each finite place `w`. -/
private theorem supportedOn_union_preimage_le {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : ∀ w : HeightOneSpectrum (𝓞 E), supportedOn E ι {w, w.conjPlace} ≤ H)
    (F : Finset (HeightOneSpectrum (𝓞 E))) :
    supportedOn E ι ((F : Set _) ∪ conjPlace ⁻¹' F) ≤ H := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert u F _ ih =>
    intro x hx
    -- Split `x` along `A = F ∪ conj F`: the part on `A` is handled by induction, and the part
    -- away from `A` is supported on `{u, conj u}`.
    have hA := Function.Involutive.preimage_union_preimage conjPlace_conjPlace
      (F : Set (HeightOneSpectrum (𝓞 E)))
    rw [← cut_mul_cut_compl hA x]
    refine H.mul_mem (ih (cut_mem_supportedOn hA x))
      (hH u (supportedOn_mono ?_ (cut_mem_supportedOn_inter _ hx)))
    intro w hw
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage,
      Finset.coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    rcases hw.2 with (h | h) | (h | h)
    · exact Or.inl h
    · exact (hw.1 (Or.inl h)).elim
    · exact Or.inr (conjPlace_conjPlace w ▸ congrArg conjPlace h)
    · exact (hw.1 (Or.inr h)).elim

/-- **Local generation of `G_f`.** A subgroup of `G_f` containing `K₀` and the elements supported
on `{w, conj w}` for every finite place `w` is all of `G_f`. -/
theorem eq_top_of_integralAdelicUnitaryGroup_le {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : integralAdelicUnitaryGroup E ι ≤ H)
    (hH : ∀ w : HeightOneSpectrum (𝓞 E), supportedOn E ι {w, w.conjPlace} ≤ H) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  -- Split `g` along `T ∪ conj T`, for a finite set `T` of places outside which `g` is integral.
  obtain ⟨T, hT⟩ := exists_finset_forall_cut_mem_integralAdelicUnitaryGroup g
  have hS := Function.Involutive.preimage_union_preimage conjPlace_conjPlace
    (T : Set (HeightOneSpectrum (𝓞 E)))
  rw [← cut_mul_cut_compl hS g]
  refine H.mul_mem (supportedOn_union_preimage_le hH _ (cut_mem_supportedOn hS g)) (hK ?_)
  exact hT _ _ (disjoint_compl_left.mono_right Set.subset_union_left)

/-! ### Containment in open subgroups away from finitely many places -/

/-- **Neighbourhoods of `1` are cut out at finitely many places on compact sets.** For a compact
set `C` of `G_f` and a neighbourhood `U` of `1`, there is a finite set `S` of finite places such
that every element of `C` trivial on `S` (supported on the complement of `S`) lies in `U`. -/
theorem exists_finset_inter_supportedOn_compl_subset {C U : Set (finiteAdelicUnitaryGroup E ι)}
    (hC : IsCompact C) (hU : U ∈ 𝓝 1) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 E)), C ∩ supportedOn E ι (↑S)ᶜ ⊆ U := by
  obtain ⟨S, hS⟩ := hC.exists_finset_inter_iInter_subset isOpen_interior
    (fun w ↦ (proj E ι w : _ → _) ⁻¹' {1})
    (fun w ↦ isClosed_singleton.preimage (continuous_proj w)) (by
      rintro g ⟨-, hg⟩
      have hg1 : g = 1 := ext_proj fun w ↦ by rw [map_one]; exact Set.mem_iInter.1 hg w
      exact hg1 ▸ mem_interior_iff_mem_nhds.2 hU)
  refine ⟨S, fun g ⟨hgC, hgS⟩ ↦ interior_subset (hS ⟨hgC, ?_⟩)⟩
  exact Set.mem_iInter₂.2 fun w hw ↦
    mem_supportedOn_iff.1 hgS w (Set.notMem_compl_iff.2 hw)

/-- **The finitely many places of an open subgroup.** For an open subgroup `H` of `G_f` there is
a finite set `S` of finite places such that `H` contains the elements of `K₀` trivial on `S`,
and such that for every finite place `w`, `H` contains the elements of `K₀` supported on
`{w, conj w}` exactly when neither `w` nor `conj w` lies in `S`. -/
theorem exists_finset_inf_supportedOn_compl_le_and_forall_iff
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 E)),
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (↑S)ᶜ ≤ H ∧
      ∀ w : HeightOneSpectrum (𝓞 E),
        integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace} ≤ H ↔
          w ∉ S ∧ w.conjPlace ∉ S := by
  classical
  -- Take `S` minimal among the finite sets of places such that `H` contains the elements of
  -- `K₀` trivial on them; one exists by compactness of `K₀`.
  obtain ⟨S₀, hS₀⟩ := exists_finset_inter_supportedOn_compl_subset
    (isCompact_integralAdelicUnitaryGroup E ι) (hH.mem_nhds H.one_mem)
  obtain ⟨S, hS, hmin⟩ := wellFounded_lt.has_min
    {S : Finset (HeightOneSpectrum (𝓞 E)) |
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (↑S)ᶜ ≤ H} ⟨S₀, fun _ hg ↦ hS₀ hg⟩
  refine ⟨S, hS, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · -- If `H` contains the elements of `K₀` supported on `P = {w, conj w}`, then removing `P`
    -- from `S` keeps the defining property: cut an element of `K₀` trivial on `S \ P` along `P`.
    have hP := preimage_conjPlace_pair w
    have hT : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (↑(S \ {w, w.conjPlace}))ᶜ ≤ H := by
      rintro g ⟨hg₀, hgT⟩
      rw [← cut_mul_cut_compl hP g]
      refine H.mul_mem (hw ⟨cut_mem_integralAdelicUnitaryGroup hP hg₀, cut_mem_supportedOn hP g⟩)
        (hS ⟨cut_mem_integralAdelicUnitaryGroup _ hg₀,
          supportedOn_mono (by
            simp only [Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton]
            exact fun _ hv hs ↦ hv.2 ⟨hs, hv.1⟩)
            (cut_mem_supportedOn_inter _ hgT)⟩)
    have heq : S \ {w, w.conjPlace} = S :=
      by_contra fun hne ↦ hmin _ hT (Finset.sdiff_subset.ssubset_of_ne hne)
    simpa only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      using (Finset.sdiff_eq_self_iff_disjoint.1 heq)
  · -- If neither `w` nor `conj w` lies in `S`, the elements supported on `{w, conj w}` are
    -- trivial on `S`.
    refine le_trans (inf_le_inf_left _ (supportedOn_mono ?_)) hS
    rintro v (rfl | rfl)
    exacts [hw.1, hw.2]

/-- **An open subgroup contains almost all local integral subgroups.** An open subgroup `H` of
`G_f` contains the elements of `K₀` supported on `{w, conj w}` for all but finitely many finite
places `w`. -/
theorem eventually_inf_supportedOn_le {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι))) :
    ∀ᶠ w in Filter.cofinite,
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace} ≤ H := by
  obtain ⟨S, -, hS⟩ := exists_finset_inf_supportedOn_compl_le_and_forall_iff hH
  filter_upwards [S.finite_toSet.union_preimage_conjPlace.compl_mem_cofinite] with w hw
  exact (hS w).2 (not_or.1 hw)

/-! ### Local retractions -/

/-- A group homomorphism `a : H →* G_f` with left inverse `r : G_f →* H` is a **local retraction
at `S`** if `a` lands in `supportedOn E ι (S ∪ conjPlace ⁻¹' S)`, `r ∘ a = id`, and `r.ker`
consists of the elements trivial on `S ∪ conjPlace ⁻¹' S`. -/
structure IsLocalRetraction {H : Type*} [Group H]
    (a : H →* finiteAdelicUnitaryGroup E ι) (r : finiteAdelicUnitaryGroup E ι →* H)
    (S : Set (HeightOneSpectrum (𝓞 E))) : Prop where
  /-- The section `a` lands in elements supported on `S ∪ conjPlace ⁻¹' S`. -/
  map_mem_supportedOn : ∀ h : H, a h ∈ supportedOn E ι (S ∪ conjPlace ⁻¹' S)
  /-- `r` is a left inverse to `a`. -/
  leftInverse : ∀ h : H, r (a h) = h
  /-- The kernel of `r` is the subgroup of elements supported off `S ∪ conjPlace ⁻¹' S`. -/
  ker_eq : r.ker = supportedOn E ι (S ∪ conjPlace ⁻¹' S)ᶜ

/-- For a local retraction `(a, r)` at `S`, the composite `a.comp r` is the canonical cut along
`S ∪ conjPlace ⁻¹' S`. -/
theorem IsLocalRetraction.comp_eq_cut {H : Type*} [Group H]
    {a : H →* finiteAdelicUnitaryGroup E ι} {r : finiteAdelicUnitaryGroup E ι →* H}
    {S : Set (HeightOneSpectrum (𝓞 E))} (h : IsLocalRetraction a r S) :
    a.comp r = cut E ι (S ∪ conjPlace ⁻¹' S)
      (Function.Involutive.preimage_union_preimage conjPlace_conjPlace S) := by
  set S' := S ∪ conjPlace ⁻¹' S
  have hS' : conjPlace ⁻¹' S' = S' :=
    Function.Involutive.preimage_union_preimage conjPlace_conjPlace S
  refine MonoidHom.ext fun g ↦ ?_
  have hker := r.eq_iff.mp (h.leftInverse (r g))
  rw [h.ker_eq, ← ker_cut hS'] at hker
  have hcut := (cut E ι S' hS').eq_iff.mpr hker
  rwa [(cut_eq_self_iff hS').mpr (h.map_mem_supportedOn (r g))] at hcut

/-- A section/retraction pair `(a, r)` with `r ∘ a = id` whose composite `a ∘ r` equals the
canonical cut along `S ∪ conjPlace ⁻¹' S` is a local retraction at `S`. -/
theorem IsLocalRetraction.of_comp_eq_cut {H : Type*} [Group H]
    {a : H →* finiteAdelicUnitaryGroup E ι} {r : finiteAdelicUnitaryGroup E ι →* H}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hleft : Function.LeftInverse r a)
    (hcomp : a.comp r = cut E ι (S ∪ conjPlace ⁻¹' S)
      (Function.Involutive.preimage_union_preimage conjPlace_conjPlace S)) :
    IsLocalRetraction a r S where
  map_mem_supportedOn h := by
    have h_eq : a h = cut E ι (S ∪ conjPlace ⁻¹' S)
        (Function.Involutive.preimage_union_preimage conjPlace_conjPlace S) (a h) := by
      rw [← hcomp, MonoidHom.comp_apply, hleft h]
    rw [h_eq]
    exact cut_mem_supportedOn _ (a h)
  leftInverse := hleft
  ker_eq := by
    rw [← ker_cut (Function.Involutive.preimage_union_preimage conjPlace_conjPlace S), ← hcomp,
      MonoidHom.ker_comp_of_injective r a hleft.injective]

/-- The image of the section `a` of a local retraction at `S` is
`supportedOn E ι (S ∪ conjPlace ⁻¹' S)`. -/
theorem IsLocalRetraction.range_eq_supportedOn {H : Type*} [Group H]
    {a : H →* finiteAdelicUnitaryGroup E ι} {r : finiteAdelicUnitaryGroup E ι →* H}
    {S : Set (HeightOneSpectrum (𝓞 E))} (h : IsLocalRetraction a r S) :
    a.range = supportedOn E ι (S ∪ conjPlace ⁻¹' S) := by
  rw [← MonoidHom.range_comp_of_surjective a r (Function.LeftInverse.surjective h.leftInverse),
    h.comp_eq_cut, range_cut]

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E) in
/-- The **cut** of `g ∈ G(s)` along a set `S` of finite places stable under conjugation: the
element with component `g_w` at the places `w ∈ S` and `1` at all other places, archimedean or
finite. It is `ofFinite (finiteAdelicUnitaryGroup.cut S (finitePart g))` (`cut_apply`). -/
def cut (s : ι → ℤˣ) (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) :
    adelicUnitaryGroup E s →* adelicUnitaryGroup E s :=
  (ofFinite E s).comp ((finiteAdelicUnitaryGroup.cut E ι S hS).comp (finitePart E s))

/-- The cut of `g ∈ G(s)` along `S` is `(1, cut S g_f)`: the image under `ofFinite` of the cut of
its finite component. -/
theorem cut_apply (s : ι → ℤˣ) {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : adelicUnitaryGroup E s) :
    cut E s S hS g =
      ofFinite E s (finiteAdelicUnitaryGroup.cut E ι S hS (finitePart E s g)) := by
  rw [cut, MonoidHom.comp_apply, MonoidHom.comp_apply]

/-- The archimedean component of the cut of `g ∈ G(s)` along `S` is `1`. -/
@[simp]
theorem infinitePart_cut (s : ι → ℤˣ) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) (g : adelicUnitaryGroup E s) :
    infinitePart E s (cut E s S hS g) = 1 := by
  rw [cut_apply, infinitePart_ofFinite]

/-- The finite component of the cut of `g ∈ G(s)` along `S` is the cut of its finite component. -/
@[simp]
theorem finitePart_cut (s : ι → ℤˣ) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) (g : adelicUnitaryGroup E s) :
    finitePart E s (cut E s S hS g) =
      finiteAdelicUnitaryGroup.cut E ι S hS (finitePart E s g) := by
  rw [cut_apply, finitePart_ofFinite]

/-- Cutting along `S` is continuous on `G(s)`. -/
@[fun_prop]
theorem continuous_cut (s : ι → ℤˣ) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) : Continuous (cut E s S hS) :=
  ((continuous_ofFinite s).comp ((finiteAdelicUnitaryGroup.continuous_cut S hS).comp
    (continuous_finitePart s))).congr fun g ↦ (cut_apply s hS g).symm

/-- **Right invariance under `G_f^S` gives left invariance.** If right translation by the finite
points supported on `S` fixes a function `f` on `G(s)`, so does left translation by them. -/
theorem apply_ofFinite_mul_eq {s : ι → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))} {X : Type*}
    {f : adelicUnitaryGroup E s → X}
    (hf : ∀ h ∈ finiteAdelicUnitaryGroup.supportedOn E ι S, ∀ g, f (g * ofFinite E s h) = f g)
    {h : finiteAdelicUnitaryGroup E ι} (hh : h ∈ finiteAdelicUnitaryGroup.supportedOn E ι S)
    (g : adelicUnitaryGroup E s) : f (ofFinite E s h * g) = f g := by
  -- `(1, h) g = g (1, g_f⁻¹ h g_f)`, and `g_f⁻¹ h g_f` is supported on `S`.
  have hconj : ofFinite E s h * g =
      g * ofFinite E s ((finitePart E s g)⁻¹ * h * finitePart E s g) := by
    refine Subtype.ext (Prod.ext ?_ ?_) <;> simp [mul_assoc]
  rw [hconj, hf _ ((MonoidHom.kerOn_normal _ _).conj_mem' h hh _) g]

/-- **Right invariance under `K₀`, checked on and off `S`.** If right translation by the elements of
`K₀` supported on a conjugation-stable set `S` and by those trivial on `S` fixes a function `f` on
`G(s)`, so does right translation by every element of `K₀`. -/
theorem apply_mul_ofFinite_eq_of_mem_integralAdelicUnitaryGroup {s : ι → ℤˣ}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) {X : Type*}
    {f : adelicUnitaryGroup E s → X}
    (hfS : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ finiteAdelicUnitaryGroup.supportedOn E ι S,
      ∀ g, f (g * ofFinite E s k) = f g)
    (hfK : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ finiteAdelicUnitaryGroup.supportedOn E ι Sᶜ,
      ∀ g, f (g * ofFinite E s k) = f g)
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralAdelicUnitaryGroup E ι)
    (g : adelicUnitaryGroup E s) : f (g * ofFinite E s k) = f g := by
  rw [← finiteAdelicUnitaryGroup.cut_compl_mul_cut hS k, map_mul, ← mul_assoc,
    hfS _ ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup hS hk,
      finiteAdelicUnitaryGroup.cut_mem_supportedOn hS k⟩,
    hfK _ ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup _ hk,
      finiteAdelicUnitaryGroup.cut_mem_supportedOn _ k⟩]

/-- **Moving a cut past a point with the same cut.** If `h` and `g` in `G(s)` have the same cut
along a conjugation-stable set `S` of finite places and `g y = z g`, then
`h · cut_S(y) = cut_S(z) · h`. -/
theorem mul_cut_eq_cut_mul_of_cut_eq {s : ι → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) {g h y z : adelicUnitaryGroup E s}
    (hgh : cut E s S hS h = cut E s S hS g) (hyz : g * y = z * g) :
    h * cut E s S hS y = cut E s S hS z * h := by
  have hf := finiteAdelicUnitaryGroup.mul_cut_eq_cut_mul_of_cut_eq hS
    (by simpa only [finitePart_cut] using congrArg (finitePart E s) hgh)
    (by simpa only [map_mul] using congrArg (finitePart E s) hyz)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp [cut_apply]
  · simpa [cut_apply] using congrArg (fun x : finiteAdelicUnitaryGroup E ι ↦ (x : GL ι 𝔸ᶠ[E])) hf

end TauCeti.adelicUnitaryGroup
