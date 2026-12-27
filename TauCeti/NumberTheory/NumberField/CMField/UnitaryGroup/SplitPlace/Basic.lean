/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Unitary.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The finite adelic unitary group at a split place

Let `E` be a CM field with finite adeles `𝔸_f`, and `G_f = U(1_n)(𝔸_f)` its finite adelic unitary
group (`TauCeti.finiteAdelicUnitaryGroup`). A finite place `w` of `E` is **split** when its
conjugate place `conj w` (`IsDedekindDomain.HeightOneSpectrum.conjPlace`) is different from `w`,
that is when the place of the maximal totally real subfield below `w` splits in `E`. The
components of `g ∈ G_f` at `w` and `conj w` determine each other
(`TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace`), and at a split place the component at `w`
alone is unconstrained: this file constructs the homomorphism

`ι_w : GL_n(E_w) → G_f`,

whose value at `g` has component `g` at `w`, the inverse transpose `(σ(g)⁻¹)ᵀ` of the conjugate
`σ(g)` of `g` at `conj w` (`σ : E_w ≃ E_{conj w}` the isomorphism extending the conjugation of `E`),
and `1` at every other place. With `y ∈ GL_n(𝔸_f)` the element with component `g` at `w` and `1`
elsewhere (`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL`), it is `ι_w(g) = y (y*)⁻¹`: the
adjoint `y*` is trivial away from `conj w`, so it commutes with `y`, and `y (y*)⁻¹` is then unitary
(`MonoidHom.mulStarInv`).

The Hecke operators of a representation of `G_f` at a split place `w` are those of `GL_n(E_w)`,
acting through `ι_w` on the vectors fixed by `ι_w(GL_n(𝒪_w))`; this is how spherical vectors and
Hecke eigenforms on unitary groups are read at split places.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw`: the homomorphism
  `ι_w : GL_n(E_w) → G_f` at a split place `w` (`hw : conj w ≠ w`).
* `TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace E ι w hw`: the homomorphism
  `j_w = ι_w ∘ θ : GL_n(E_w) → G_f` for the inverse transpose `θ(h) = (hᵀ)⁻¹`, whose value at `h`
  has component `(hᵀ)⁻¹` at `w`, the conjugate `σ(h)` at `conj w` and `1` elsewhere.
* `TauCeti.integralAdelicUnitaryGroup.ofSplitPlace E ι w hw`: the restriction of `ι_w`
  to `GL_n(𝒪_w)`, with codomain the integral adelic unitary group `K₀`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.commute_ofAdicCompletionGL_star`: at a split place `w`, an
  element of `GL_n(𝔸_f)` trivial away from `w` commutes with the adjoint of any other such element.
* `TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlace_self`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_ofSplitPlace`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlace_of_ne`: the components of `ι_w(g)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_apply_self`: the entries of `ι_w(g)` at `w`.
* `TauCeti.finiteAdelicUnitaryGroup.cutGL_indicatorOne_ofSplitPlace`: the matrix that is `ι_w(g)` at
  `w` and `1` elsewhere is the element `y` above.
* `TauCeti.finiteAdelicUnitaryGroup.coe_dualOfSplitPlace`: `j_w(h)` is the inverse transpose of
  `ι_w(h)` in `GL_n(𝔸_f)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_injective`,
  `TauCeti.finiteAdelicUnitaryGroup.continuous_ofSplitPlace`: `ι_w` is injective and continuous.
* `TauCeti.finiteAdelicUnitaryGroup.range_ofSplitPlace_eq_supportedOn`: the image of `ι_w` is
  `supportedOn E ι {w, conj w}`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_mem_supportedOn`,
  `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_mem_supportedOn_compl_pair`: `ι_w(g)` lies in
  `supportedOn {w, conj w}` and in `supportedOn {u, conj u}ᶜ` whenever `u ∉ {w, conj w}`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_mem_integralAdelicUnitaryGroup_iff`:
  `ι_w(g) ∈ K₀` exactly when `g ∈ GL_n(𝒪_w)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_scalar_mem_integralAdelicUnitaryGroup`:
  `ι_w(u) ∈ K₀` for a unit scalar `u`.
* `TauCeti.integralAdelicUnitaryGroup.integralProj_ofSplitPlace_self`,
  `TauCeti.integralAdelicUnitaryGroup.integralProj_ofSplitPlace_of_ne`: the integral embedding
  recovers its input at `w` and has component `1` away from `w` and `conj w`.
* `TauCeti.integralAdelicUnitaryGroup.ofSplitPlace_injective`: the integral embedding is injective.
* `TauCeti.finiteAdelicUnitaryGroup.commute_ofSplitPlace`: elements trivial at `w` and `conj w`
  commute with the image of `ι_w`.
* `TauCeti.finiteAdelicUnitaryGroup.isLocalRetraction_ofSplitPlace`: `(ι_w, proj_w)` is a local
  retraction at `{w}`.
* `TauCeti.finiteAdelicUnitaryGroup.commute_ofSplitPlace_of_ne`: embeddings at distinct,
  non-conjugate split places commute.
* `TauCeti.finiteAdelicUnitaryGroup.cut_pair_eq_ofSplitPlace`: cutting `g ∈ G_f` along
  `{w, w.conjPlace}` recovers `ι_w(g_w)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_proj_mul_cut_compl`: every `g ∈ G_f` factors as
  `ι_w(g_w)` times its cut off `{w, w.conjPlace}`.
* `TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_integralProj_eq`: for any family of
  places pairwise distinct and pairwise non-conjugate (so all split), every family of local integral
  matrices `kᵢ ∈ GL_n(𝒪_{wᵢ})` lifts to `g ∈ K₀` supported on the places and their conjugates.
* `TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_transpose`,
  `TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_injective`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_dualOfSplitPlace_self`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_dualOfSplitPlace`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_dualOfSplitPlace_of_ne`: `j_w(hᵀ) = ι_w(h⁻¹)`, `j_w` is
  injective, and the components of `j_w(h)`.
* `TauCeti.finiteAdelicUnitaryGroup.inverseTranspose_map_proj_dualOfSplitPlace`: `κ ↦ (κ_wᵀ)⁻¹`
  retracts `j_w`.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93.

## Attribution

The homomorphism `ι_w` and the statements on its components, its image and its integral points
are those of `New.ofSplitPlace`, `New.range_ofSplitPlace` and `New.ofSplitPlace_mem_stdLevel` in
the files `src/Lib/Adelic/Unitary/Defs.lean` and
`src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), and the family
lift `TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_integralProj_eq` follows
`New.exists_reduceFamily_eq` in `src/Lib/Adelic/Unitary/CongruenceLevels.lean` of grh-lean; the
formalization here, through the factorisation `ι_w(g) = y (y*)⁻¹`, is independent of that code.

`TauCeti.finiteAdelicUnitaryGroup.range_ofSplitPlace_eq_supportedOn` and
`TauCeti.finiteAdelicUnitaryGroup.isLocalRetraction_ofSplitPlace` are adapted from
`New.isLocalRetraction_ofSplitPlace` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

`TauCeti.finiteAdelicUnitaryGroup.commute_ofSplitPlace_of_ne` is adapted from Tau Ceti PR #50096 by
sqrt-of-2.

The dual embedding `TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace` is adapted from
`New.Variety.conjAtSplit` in `src/Lib/Shimura/HeckeTower/HeckeData.lean`, and its retraction
identity `TauCeti.finiteAdelicUnitaryGroup.inverseTranspose_map_proj_dualOfSplitPlace` from
`New.Variety.dualComponent_conjAtSplit` in `src/Lib/Shimura/HeckeTower/Model.lean`, of the
Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace IsDedekindDomain.FiniteAdeleRing

/-- The adjoint of the element of `GL_n(𝔸_f)` with component `g` at `w` and `1` elsewhere is `1`
away from `conj w`. -/
@[simp]
theorem map_proj_star_ofAdicCompletionGL_of_ne {u w : HeightOneSpectrum (𝓞 E)}
    (h : u ≠ w.conjPlace) (g : GL ι (w.adicCompletion E)) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E)
      (star (ofAdicCompletionGL E w g)) = 1 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v.conjPlace := ⟨u.conjPlace, (conjPlace_conjPlace u).symm⟩
  have hv : v ≠ w := fun hvw ↦ h (hvw ▸ rfl)
  exact map_proj_conjPlace_star_eq_one (map_proj_ofAdicCompletionGL_of_ne hv g)

/-- At a split place `w`, the element of `GL_n(𝔸_f)` with component `a` at `w` and `1` elsewhere
commutes with the adjoint of the element with component `b` at `w` and `1` elsewhere, which is
trivial away from `conj w ≠ w`. -/
theorem commute_ofAdicCompletionGL_star {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (a b : GL ι (w.adicCompletion E)) :
    Commute (ofAdicCompletionGL E w a) (star (ofAdicCompletionGL E w b)) :=
  commute_of_forall_map_proj_eq_one_or fun u ↦ by
    rcases eq_or_ne u w with rfl | hu
    · exact Or.inr (map_proj_star_ofAdicCompletionGL_of_ne hw.symm b)
    · exact Or.inl (map_proj_ofAdicCompletionGL_of_ne hu a)

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

namespace finiteAdelicUnitaryGroup

variable (E ι) in
/-- The **embedding `ι_w : GL_n(E_w) → G_f` at a split place** `w` (`conj w ≠ w`): `ι_w(g)` has
component `g` at `w`, the inverse transpose of the conjugate of `g` at `conj w`
(`proj_conjPlace_ofSplitPlace`), and `1` at every other place. It is `y (y*)⁻¹` for the element
`y = ofAdicCompletionGL E w g` of `GL_n(𝔸_f)` with component `g` at `w` and `1` elsewhere
(`coe_ofSplitPlace`). -/
def ofSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    GL ι (w.adicCompletion E) →* finiteAdelicUnitaryGroup E ι :=
  (ofAdicCompletionGL E w).mulStarInv (commute_ofAdicCompletionGL_star hw)

variable {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- `ι_w(g) = y (y*)⁻¹` for the element `y` of `GL_n(𝔸_f)` with component `g` at `w` and `1`
elsewhere. -/
@[simp]
theorem coe_ofSplitPlace (g : GL ι (w.adicCompletion E)) :
    (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) =
      ofAdicCompletionGL E w g * (star (ofAdicCompletionGL E w g))⁻¹ :=
  MonoidHom.coe_mulStarInv_apply _ _ g

/-- The component of `ι_w(g)` at `w` is `g`. -/
@[simp]
theorem proj_ofSplitPlace_self (g : GL ι (w.adicCompletion E)) :
    proj E ι w (ofSplitPlace E ι w hw g) = g := by
  rw [proj_eq_map, coe_ofSplitPlace, map_mul, map_inv, map_proj_ofAdicCompletionGL_self,
    map_proj_star_ofAdicCompletionGL_of_ne hw.symm, inv_one, mul_one]

/-- The entries of `ι_w(g)` at the place `w` are those of `g`. -/
theorem ofSplitPlace_apply_self (g : GL ι (w.adicCompletion E)) (i j : ι) :
    ((ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j w =
      (g : Matrix ι ι (w.adicCompletion E)) i j := by
  have h := proj_ofSplitPlace_self hw g
  rw [proj_eq_map] at h
  rw [apply_eq_map_proj_apply, h]

/-- The cut of `ι_w(g)` along the place `w` has component `g` at `w` and `1` elsewhere. -/
theorem cutGL_indicatorOne_ofSplitPlace (g : GL ι (w.adicCompletion E)) :
    (isIdempotentElem_indicatorOne (K := E) {w}).cutGL
        (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) =
      ofAdicCompletionGL E w g := by
  refine Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext E fun v ↦ ?_
  rw [IsIdempotentElem.val_cutGL, apply_eq_map_proj_apply (ofAdicCompletionGL E w g)]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, FiniteAdeleRing.add_apply,
    FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply]
  rcases eq_or_ne v w with rfl | hv
  · have h := proj_ofSplitPlace_self hw g
    rw [proj_eq_map] at h
    rw [apply_eq_map_proj_apply, h, map_proj_ofAdicCompletionGL_self,
      indicatorOne_apply_of_mem (Set.mem_singleton _)]
    simp
  · rw [map_proj_ofAdicCompletionGL_of_ne hv, indicatorOne_apply_of_notMem (by simpa using hv)]
    simp [Matrix.one_apply, apply_ite (fun a : 𝔸ᶠ[E] ↦ a v)]

/-- The component of `ι_w(g)` at `conj w` is `(σ(g)⁻¹)ᵀ`, for the isomorphism
`σ : E_w ≃ E_{conj w}` extending the conjugation of `E`. -/
@[simp]
theorem proj_conjPlace_ofSplitPlace (g : GL ι (w.adicCompletion E)) :
    proj E ι w.conjPlace (ofSplitPlace E ι w hw g) =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
          w.adicCompletion E →+* w.conjPlace.adicCompletion E) g) := by
  rw [proj_conjPlace, proj_ofSplitPlace_self]

/-- The component of `ι_w(g)` at a place other than `w` and `conj w` is `1`. -/
@[simp]
theorem proj_ofSplitPlace_of_ne {u : HeightOneSpectrum (𝓞 E)} (hu : u ≠ w)
    (hu' : u ≠ w.conjPlace) (g : GL ι (w.adicCompletion E)) :
    proj E ι u (ofSplitPlace E ι w hw g) = 1 := by
  rw [proj_eq_map, coe_ofSplitPlace, map_mul, map_inv, map_proj_ofAdicCompletionGL_of_ne hu,
    map_proj_star_ofAdicCompletionGL_of_ne hu', inv_one, mul_one]

/-- The component at `w` is a left inverse of `ι_w`. -/
theorem leftInverse_proj_ofSplitPlace :
    Function.LeftInverse (proj E ι w) (ofSplitPlace E ι w hw) :=
  proj_ofSplitPlace_self hw

/-- `ι_w` is injective. -/
theorem ofSplitPlace_injective : Function.Injective (ofSplitPlace E ι w hw) :=
  (leftInverse_proj_ofSplitPlace hw).injective

/-- `ι_w` is continuous. -/
@[fun_prop]
theorem continuous_ofSplitPlace : Continuous (ofSplitPlace E ι w hw) := by
  have hy := continuous_ofAdicCompletionGL (ι := ι) (K := E) w
  exact continuous_induced_rng.2 <|
    (continuous_congr (coe_ofSplitPlace hw)).2 (hy.mul hy.star.inv)

/-- **`ι_w(g)` is supported on `{w, w.conjPlace}`.** -/
theorem ofSplitPlace_mem_supportedOn {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : GL ι (w.adicCompletion E)) :
    ofSplitPlace E ι w hw g ∈
      supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) := by
  rw [mem_supportedOn_iff]
  intro u hu
  obtain ⟨huw, huwc⟩ : u ≠ w ∧ u ≠ w.conjPlace := by simpa [not_or] using hu
  exact proj_ofSplitPlace_of_ne hw huw huwc g

/-- At a split place `w`, `(ofSplitPlace E ι w hw, proj E ι w)` is a local retraction at `{w}`:
`ofSplitPlace` lands in elements supported on `{w, w.conjPlace}`, `proj` is a left inverse, and
`ker (proj E ι w)` consists of elements trivial on `{w, w.conjPlace}`. -/
theorem isLocalRetraction_ofSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    IsLocalRetraction (ofSplitPlace E ι w hw) (proj E ι w) {w} := by
  refine ⟨fun g ↦ ?_, fun g ↦ proj_ofSplitPlace_self hw g, ?_⟩
  · rw [Function.Involutive.singleton_union_preimage conjPlace_conjPlace w]
    exact ofSplitPlace_mem_supportedOn hw g
  · rw [Function.Involutive.singleton_union_preimage conjPlace_conjPlace w]
    exact ker_proj_eq_supportedOn_compl_pair w

/-- **The image of `ι_w`** is `supportedOn E ι {w, w.conjPlace}`: the subgroup of elements of `G_f`
whose component at every place other than `w` and `conj w` is `1`. -/
theorem range_ofSplitPlace_eq_supportedOn :
    (ofSplitPlace E ι w hw).range = supportedOn E ι {w, w.conjPlace} := by
  rw [← Function.Involutive.singleton_union_preimage conjPlace_conjPlace w]
  exact (isLocalRetraction_ofSplitPlace w hw).range_eq_supportedOn

/-- **`ι_w(g)` lies in `K₀` exactly when `g ∈ GL_n(𝒪_w)`.** -/
theorem ofSplitPlace_mem_integralAdelicUnitaryGroup_iff {g : GL ι (w.adicCompletion E)} :
    ofSplitPlace E ι w hw g ∈ integralAdelicUnitaryGroup E ι ↔
      g ∈ (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  rw [mem_integralAdelicUnitaryGroup_iff_of_mem_supportedOn_iUnion_pair (w := fun _ : Unit ↦ w)
    (by rw [Set.iUnion_const]; exact ofSplitPlace_mem_supportedOn hw g), forall_const,
    proj_ofSplitPlace_self]

/-- A unit scalar at a split place `w` gives a point of `K₀`. -/
theorem ofSplitPlace_scalar_mem_integralAdelicUnitaryGroup {u : (w.adicCompletion E)ˣ}
    (hu : Valued.v (u : w.adicCompletion E) = 1) :
    ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι u) ∈ integralAdelicUnitaryGroup E ι := by
  have hu' : IsUnit (⟨u, (mem_adicCompletionIntegers _ _ _).2 hu.le⟩ :
      w.adicCompletionIntegers E) :=
    adicCompletionIntegers.isUnit_iff_valued_eq_one.2 hu
  exact (ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2
    ⟨GeneralLinearGroup.scalar ι hu'.unit,
      (GeneralLinearGroup.map_scalar _ _).trans (congrArg _ (Units.ext rfl))⟩

/-- The conjugate-place embedding recovers `ι_w(g)` from its component at `conj w`. -/
theorem ofSplitPlace_proj_conjPlace_ofSplitPlace (g : GL ι (w.adicCompletion E)) :
    ofSplitPlace E ι w.conjPlace (conjPlace_conjPlace_ne hw)
      (proj E ι w.conjPlace (ofSplitPlace E ι w hw g)) = ofSplitPlace E ι w hw g := by
  obtain ⟨k, hk⟩ : ofSplitPlace E ι w hw g ∈
      (ofSplitPlace E ι w.conjPlace (conjPlace_conjPlace_ne hw)).range := by
    rw [range_ofSplitPlace_eq_supportedOn, conjPlace_conjPlace, Set.pair_comm w.conjPlace w]
    exact ofSplitPlace_mem_supportedOn hw g
  rw [← hk, proj_ofSplitPlace_self]

/-- **`ι_w(g)` is trivial at `{u, u.conjPlace}` whenever `u ∉ {w, w.conjPlace}`.** -/
theorem ofSplitPlace_mem_supportedOn_compl_pair {w u : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (huw : u ≠ w) (huwc : u ≠ w.conjPlace)
    (g : GL ι (w.adicCompletion E)) :
    ofSplitPlace E ι w hw g ∈
      supportedOn E ι ({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
  refine supportedOn_mono ?_ (ofSplitPlace_mem_supportedOn hw g)
  intro p hp hpu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hpu
  rcases hp with rfl | rfl <;> rcases hpu with h | h
  · exact huw h.symm
  · exact huwc (by rw [← HeightOneSpectrum.conjPlace_conjPlace u, ← h])
  · exact huwc h.symm
  · have h' := congrArg HeightOneSpectrum.conjPlace h
    simp only [HeightOneSpectrum.conjPlace_conjPlace] at h'
    exact huw h'.symm

/-- **Elements trivial at `w` and `conj w` commute with the image of `ι_w`.** -/
theorem commute_ofSplitPlace {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (h : GL ι (w.adicCompletion E)) : Commute g (ofSplitPlace E ι w hw h) :=
  commute_of_mem_supportedOn_of_disjoint disjoint_compl_left hg (ofSplitPlace_mem_supportedOn hw h)

/-- **Embeddings at distinct, non-conjugate split places commute.** -/
theorem commute_ofSplitPlace_of_ne {u v : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hv : v.conjPlace ≠ v) (huv : v ≠ u) (huv' : v ≠ u.conjPlace) (g : GL ι (u.adicCompletion E))
    (h : GL ι (v.adicCompletion E)) :
    Commute (ofSplitPlace E ι u hu g) (ofSplitPlace E ι v hv h) :=
  commute_ofSplitPlace hv (ofSplitPlace_mem_supportedOn_compl_pair hu huv huv' g) h

/-- Cutting `g ∈ G_f` along `{w, w.conjPlace}` at a split place `w` recovers
`ofSplitPlace E ι w hw (proj E ι w g)`. -/
theorem cut_pair_eq_ofSplitPlace {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : finiteAdelicUnitaryGroup E ι) :
    cut E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) (preimage_conjPlace_pair w) g =
      ofSplitPlace E ι w hw (proj E ι w g) := by
  simp only [← Function.Involutive.singleton_union_preimage conjPlace_conjPlace w]
  exact (DFunLike.congr_fun (isLocalRetraction_ofSplitPlace w hw).comp_eq_cut g).symm

/-- Every element `g ∈ G_f` factors at a split place `w` as the product of its split-place
component `ofSplitPlace E ι w hw (proj E ι w g)` and its cut off `{w, w.conjPlace}`. -/
theorem ofSplitPlace_proj_mul_cut_compl {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : finiteAdelicUnitaryGroup E ι) :
    ofSplitPlace E ι w hw (proj E ι w g) * cutComplPair E ι w g = g := by
  rw [← cut_pair_eq_ofSplitPlace hw g]
  exact cut_mul_cut_compl (preimage_conjPlace_pair w) g

/-! ### The dual embedding `j_w = ι_w ∘ θ` -/

variable (E ι) in
/-- The homomorphism `j_w : GL_n(E_w) → G_f` at a split place `w` (`conj w ≠ w`): `j_w(h)` has
component `(hᵀ)⁻¹` at `w`, the conjugate of `h` at `conj w` and `1` elsewhere. It is the
embedding `ι_w` (`ofSplitPlace`) composed with the inverse transpose. -/
def dualOfSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    GL ι (w.adicCompletion E) →* finiteAdelicUnitaryGroup E ι :=
  (ofSplitPlace E ι w hw).comp GeneralLinearGroup.inverseTranspose.toMonoidHom

/-- `j_w(h) = ι_w((hᵀ)⁻¹)`. -/
theorem dualOfSplitPlace_apply (h : GL ι (w.adicCompletion E)) :
    dualOfSplitPlace E ι w hw h = ofSplitPlace E ι w hw (GeneralLinearGroup.inverseTranspose h) :=
  (rfl)

/-- `j_w(hᵀ) = ι_w(h⁻¹)`. -/
theorem dualOfSplitPlace_transpose (h : GL ι (w.adicCompletion E)) :
    dualOfSplitPlace E ι w hw (GeneralLinearGroup.transposeMulEquiv ι h).unop =
      ofSplitPlace E ι w hw h⁻¹ := by
  rw [dualOfSplitPlace_apply, GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- `j_w` is injective. -/
theorem dualOfSplitPlace_injective : Function.Injective (dualOfSplitPlace E ι w hw) :=
  (ofSplitPlace_injective hw).comp GeneralLinearGroup.inverseTranspose.injective

/-- The component of `j_w(h)` at `w` is `(hᵀ)⁻¹`. -/
@[simp]
theorem proj_dualOfSplitPlace_self (h : GL ι (w.adicCompletion E)) :
    proj E ι w (dualOfSplitPlace E ι w hw h) = GeneralLinearGroup.inverseTranspose h :=
  proj_ofSplitPlace_self hw _

/-- **`h ↦ j_w(h)` is retracted by `κ ↦ (κ_wᵀ)⁻¹`**: the inverse transpose of the component of
`j_w(h)` at `w` is `h`. -/
@[simp]
theorem inverseTranspose_map_proj_dualOfSplitPlace (h : GL ι (w.adicCompletion E)) :
    GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
      (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) (dualOfSplitPlace E ι w hw h)) =
      h := by
  rw [← proj_eq_map, proj_dualOfSplitPlace_self,
    GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- The component of `j_w(h)` at `conj w` is `σ(h)`, for the isomorphism `σ : E_w ≃ E_{conj w}`
extending the conjugation of `E`. -/
@[simp]
theorem proj_conjPlace_dualOfSplitPlace (h : GL ι (w.adicCompletion E)) :
    proj E ι w.conjPlace (dualOfSplitPlace E ι w hw h) =
      GeneralLinearGroup.map
        (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
          w.adicCompletion E →+* w.conjPlace.adicCompletion E) h := by
  rw [dualOfSplitPlace_apply, proj_conjPlace_ofSplitPlace]
  -- `σ` commutes with `θ` (`GeneralLinearGroup.map` is `Units.map` of the entrywise map), and
  -- `θ` is an involution
  exact (Matrix.GeneralLinearGroup.map_inverseTranspose _ _).symm.trans
    (congrArg _ (GeneralLinearGroup.inverseTranspose_inverseTranspose h))

/-- The component of `j_w(h)` at a place other than `w` and `conj w` is `1`. -/
@[simp]
theorem proj_dualOfSplitPlace_of_ne {u : HeightOneSpectrum (𝓞 E)} (hu : u ≠ w)
    (hu' : u ≠ w.conjPlace) (h : GL ι (w.adicCompletion E)) :
    proj E ι u (dualOfSplitPlace E ι w hw h) = 1 :=
  proj_ofSplitPlace_of_ne hw hu hu' _

/-- `j_w(h)` is the inverse transpose of `ι_w(h)` in `GL_n(𝔸_f)`. -/
theorem coe_dualOfSplitPlace (h : GL ι (w.adicCompletion E)) :
    (dualOfSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.inverseTranspose (ofSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) := by
  -- compare the components at every place
  have h_comp (u : HeightOneSpectrum (𝓞 E)) :
      GeneralLinearGroup.map (FiniteAdeleRing.proj E u : 𝔸ᶠ[E] →+* u.adicCompletion E)
          (dualOfSplitPlace E ι w hw h) =
        GeneralLinearGroup.map (FiniteAdeleRing.proj E u : 𝔸ᶠ[E] →+* u.adicCompletion E)
          (GeneralLinearGroup.inverseTranspose (ofSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E])) := by
    rw [GeneralLinearGroup.map_inverseTranspose, ← proj_eq_map, ← proj_eq_map]
    by_cases hu : u = w
    · subst hu
      rw [proj_dualOfSplitPlace_self, proj_ofSplitPlace_self]
    by_cases hu' : u = w.conjPlace
    · subst hu'
      rw [proj_conjPlace_dualOfSplitPlace, proj_conjPlace_ofSplitPlace,
        GeneralLinearGroup.inverseTranspose_inverseTranspose]
    · rw [proj_dualOfSplitPlace_of_ne hw hu hu', proj_ofSplitPlace_of_ne hw hu hu', map_one]
  exact FiniteAdeleRing.generalLinearGroup_ext h_comp

end finiteAdelicUnitaryGroup

namespace integralAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

variable (E ι) in
/-- Embed `GL_n(𝒪_w)` into the integral adelic unitary group at the split pair `w, conj w`. -/
def ofSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    GL ι (w.adicCompletionIntegers E) →* integralAdelicUnitaryGroup E ι :=
  ((finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw).comp
    (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype)).codRestrict _ fun g ↦
      (ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2 ⟨g, rfl⟩

/-- The integral split embedding is the finite adelic split embedding after extending scalars. -/
@[simp] theorem coe_ofSplitPlace (w : HeightOneSpectrum (𝓞 E))
    (hw : w.conjPlace ≠ w) (g : GL ι (w.adicCompletionIntegers E)) :
    (ofSplitPlace E ι w hw g : finiteAdelicUnitaryGroup E ι) =
      finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
        (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype g) := (rfl)

/-- The integral component at the chosen split place recovers the input matrix. -/
@[simp]
theorem integralProj_ofSplitPlace_self {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : GL ι (w.adicCompletionIntegers E)) :
    integralProj E ι w (ofSplitPlace E ι w hw g) = g := by
  rw [integralProj_eq_iff, coe_ofSplitPlace, proj_ofSplitPlace_self]

/-- The integral component away from the split place and its conjugate is `1`. -/
@[simp]
theorem integralProj_ofSplitPlace_of_ne {w u : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hu : u ≠ w) (hu' : u ≠ w.conjPlace) (g : GL ι (w.adicCompletionIntegers E)) :
    integralProj E ι u (ofSplitPlace E ι w hw g) = 1 := by
  rw [integralProj_eq_iff, coe_ofSplitPlace, proj_ofSplitPlace_of_ne hw hu hu', map_one]

/-- The integral split-place embedding is injective. -/
theorem ofSplitPlace_injective (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    Function.Injective (ofSplitPlace E ι w hw) :=
  (Function.LeftInverse.injective (integralProj_ofSplitPlace_self hw))

/-- **Prescribing integral components at places pairwise distinct and non-conjugate.** For any
family `w` of finite places with `wᵢ ≠ wⱼ` for `i ≠ j` and `conj wᵢ ≠ wⱼ` for all `i, j` (so
every `wᵢ` is split), every family of local integral matrices `kᵢ ∈ GL_n(𝒪_{wᵢ})` lifts to an
element `g ∈ K₀` supported on the places `wᵢ` and their conjugates with `g_{wᵢ} = kᵢ`. -/
theorem exists_mem_supportedOn_integralProj_eq {σ : Type*}
    {w : σ → HeightOneSpectrum (𝓞 E)} (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (k : ∀ i, GL ι ((w i).adicCompletionIntegers E)) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (g : finiteAdelicUnitaryGroup E ι) ∈
          supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) ∧
        ∀ i, integralProj E ι (w i) g = k i := by
  classical
  let f (u : HeightOneSpectrum (𝓞 E)) : GL ι (u.adicCompletionIntegers E) :=
    if h : ∃ i, w i = u then h.choose_spec ▸ k h.choose else 1
  have hf_w (i : σ) : f (w i) = k i := by
    have h1 : ∃ j, w j = w i := ⟨i, rfl⟩
    simp only [f, h1, ↓reduceDIte]
    have htr {j : σ} (h : w j = w i) : h ▸ k j = k i := by
      obtain rfl : j = i := hw h
      rfl
    exact htr h1.choose_spec
  have hf_ne {u : HeightOneSpectrum (𝓞 E)} (hu : ∀ i, w i ≠ u) : f u = 1 := by
    have h1 : ¬ ∃ i, w i = u := fun ⟨i, hi⟩ ↦ hu i hi
    simp only [f, h1, ↓reduceDIte]
  let y : GL ι 𝔸ᶠ[E] := FiniteAdeleRing.ofLocalIntegralGL E ι f
  have hstar_proj {u : HeightOneSpectrum (𝓞 E)} (hu : ∀ i, (w i).conjPlace ≠ u) :
      GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E)
        (star y) = 1 := by
    obtain ⟨v, rfl⟩ : ∃ v, u = v.conjPlace := ⟨u.conjPlace, (conjPlace_conjPlace u).symm⟩
    have hv : ∀ i, w i ≠ v := fun i h ↦ hu i (h ▸ rfl)
    exact FiniteAdeleRing.map_proj_conjPlace_star_eq_one <| by
      rw [FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne hv, map_one]
  have hcomm : Commute y (star y) :=
    FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or fun u ↦ by
      by_cases h : ∃ i, w i = u
      · obtain ⟨i, rfl⟩ := h
        exact Or.inr (hstar_proj fun j ↦ hconj j i)
      · exact Or.inl (by
          rw [FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne fun i hi ↦ h ⟨i, hi⟩, map_one])
  refine ⟨ofMulStarInv (FiniteAdeleRing.ofLocalIntegralGL_mem_range_integralGL f) hcomm, ?_,
    fun i ↦ ?_⟩
  · refine mem_supportedOn_iff.2 fun u hu ↦ ?_
    have hw_ne : ∀ i, w i ≠ u := fun i h ↦ hu (Set.mem_iUnion.2 ⟨i, by simp [h]⟩)
    have hwc_ne : ∀ i, (w i).conjPlace ≠ u := fun i h ↦ hu (Set.mem_iUnion.2 ⟨i, by simp [h]⟩)
    rw [proj_ofMulStarInv, FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne hw_ne, map_one,
      hstar_proj hwc_ne, inv_one, mul_one]
  · rw [integralProj_eq_iff, proj_ofMulStarInv, FiniteAdeleRing.map_proj_ofLocalIntegralGL,
      hf_w i, hstar_proj fun j ↦ hconj j i, inv_one, mul_one]

end integralAdelicUnitaryGroup

end TauCeti
