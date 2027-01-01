/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.NullPair
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Subspace
import TauCeti.LinearAlgebra.BilinearForm.Null.Pair

/-!
# The two future null rays normal to a spacelike surface of codimension two

Let `F : S → M` be a map into a manifold with a Lorentzian metric `g` and a time orientation `τ`.
Where the differential of `F` is injective with spacelike image of codimension two, that is, where
the form induced on `T_y S` is positive definite and `dim S + 2 = dim M`, the normal space at `y` is
a Lorentzian plane. It contains exactly two rays of future-directed null vectors. Spanning vectors
`p`, `q` of the two rays can be normalized by `g(p, q) = -2`; the pair `(p, q)` is then unique up to
the changes `(c p, c⁻¹ q)` with `c > 0` and the exchange of `p` and `q`.

Such a pair at one point extends to fields along `F` that form such pairs near that point. For a
metric of class `C^k` and a map that is `C^m` at the point, the fields are `C^n` at the point, for
all `n ≤ k` with `n + 1 ≤ m`. For this it is enough that the induced form is nondegenerate there. No
orientation of the normal planes is used: the order of the two rays is that of the given pair.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.IsSpacelikeCodimTwo`: spacelike immersions of codimension two.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureNullNormal`: the future-directed null
  normal vectors of a map at a point.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsNullNormalPair`: two such vectors with
  `g(p, q) = -2`.

## Main results

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `exists_isNullNormalPair`: normalized pairs exist.
* `IsNullNormalPair.isFutureNullNormal_iff`: the future-directed null normal vectors are the
  positive multiples of `p` and of `q`.
* `IsNullNormalPair.exists_pos_eq_smul_or_eq_smul`: uniqueness of the pair.
* `IsNullNormalPair.exists_contMDiffAt`: local fields of normalized pairs.
* `isFutureNullNormal_neg_iff` and `isNullNormalPair_neg_iff`: the opposite time orientation.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, §3.
-/

public section

noncomputable section

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} {F : S → M} {y : S}

variable (J g F) in
/-- A **spacelike immersion of codimension two** into a Lorentzian manifold: a `C¹` immersion
`F : S → M` with `dim S + 2 = dim M` whose induced form is positive definite at every point. -/
structure IsSpacelikeCodimTwo : Prop where
  /-- The map is a `C¹` immersion. -/
  isImmersion : Manifold.IsImmersion J I 1 F
  /-- The source has codimension two. -/
  finrank_add_two : finrank ℝ E' + 2 = finrank ℝ E
  /-- The induced form is positive definite. -/
  posDef (y : S) : (g.val.inducedForm J F y).toQuadraticMap.PosDef

section NormalPlane

variable (hdim : finrank ℝ E' + 2 = finrank ℝ E)
  (hpos : (g.val.inducedForm J F y).toQuadraticMap.PosDef)
include hpos

/-- Where the induced form is positive definite, there is a timelike normal vector. -/
private theorem exists_isTimelike_mem :
    ∃ t ∈ g.val.orthogonalNormalSpace J F y, (g (F y)).toBilinForm.IsTimelike t := by
  rw [ContMDiffNondegenerateMetric.orthogonalNormalSpace_def, val_apply]
  refine (g.isLorentzian (F y)).exists_isTimelike_orthogonal_iff.2 ?_
  rintro _ ⟨v, rfl⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact LinearMap.BilinForm.isSpacelike_iff.2 (.inl (by simpa using hpos v hv))

/-- Where the induced form is positive definite, every time orientation has a future-directed
timelike normal vector. -/
private theorem exists_isFutureTimelike_mem (τ : g.TimeOrientation) :
    ∃ t ∈ g.val.orthogonalNormalSpace J F y, τ.IsFutureTimelike t := by
  obtain ⟨t, ht, htt⟩ := exists_isTimelike_mem hpos
  by_cases h : τ.IsFutureTimelike t
  · exact ⟨t, ht, h⟩
  · rw [← TimeOrientation.isFutureTimelike_neg_iff_not htt,
      TimeOrientation.isFutureTimelike_neg_iff] at h
    exact ⟨-t, neg_mem ht, h⟩

/-- Where the induced form is positive definite, the metric is Lorentzian on the normal space. -/
theorem isLorentzian_restrict_orthogonalNormalSpace :
    ((g (F y)).toBilinForm.restrict (g.val.orthogonalNormalSpace J F y)).IsLorentzian :=
  (g.isLorentzian (F y)).isLorentzian_restrict_iff.2 (exists_isTimelike_mem hpos)

include hdim

/-- The normal space of a spacelike immersion of codimension two is a plane. -/
theorem finrank_orthogonalNormalSpace_eq_two :
    finrank ℝ (g.val.orthogonalNormalSpace J F y) = 2 := by
  have : FiniteDimensional ℝ E := (g.isLorentzian (F y)).finiteDimensional
  have h := g.val.finrank_orthogonalNormalSpace_add_finrank
    (g.val.injective_mfderiv_of_nondegenerate_inducedForm
      (g.val.nondegenerate_inducedForm_of_posDef hpos))
  omega

end NormalPlane

namespace TimeOrientation

variable (τ : g.TimeOrientation)

/-! ### Future-directed null normal vectors -/

variable (J F y) in
/-- A **future-directed null normal vector** of a map `F` at `y`: a vector at `F y` that is
orthogonal to the image of `dF_y`, null, and future-directed. -/
def IsFutureNullNormal (v : TangentSpace I (F y)) : Prop :=
  v ∈ g.val.orthogonalNormalSpace J F y ∧ g (F y) v v = 0 ∧ τ.IsFutureCausal v

variable (J F y) in
/-- A **normalized pair of null normals** of a map `F` at `y`: two future-directed null normal
vectors `p`, `q` with `g(p, q) = -2`. -/
structure IsNullNormalPair (p q : TangentSpace I (F y)) : Prop where
  /-- The first vector is a future-directed null normal vector. -/
  left : τ.IsFutureNullNormal J F y p
  /-- The second vector is a future-directed null normal vector. -/
  right : τ.IsFutureNullNormal J F y q
  /-- The normalization. -/
  apply_eq : g (F y) p q = -2

variable {τ} {p q v : TangentSpace I (F y)}

theorem isFutureNullNormal_iff : τ.IsFutureNullNormal J F y v ↔
    v ∈ g.val.orthogonalNormalSpace J F y ∧ g (F y) v v = 0 ∧ τ.IsFutureCausal v :=
  Iff.rfl

/-- A vector is a future-directed null normal vector for the opposite time orientation exactly when
its negative is one for the given time orientation. -/
theorem isFutureNullNormal_neg_iff :
    (-τ).IsFutureNullNormal J F y v ↔ τ.IsFutureNullNormal J F y (-v) := by
  simp [isFutureNullNormal_iff, isFutureCausal_neg_iff]

/-- Two vectors are a normalized pair of null normals for the opposite time orientation exactly when
their negatives are one for the given time orientation. -/
theorem isNullNormalPair_neg_iff :
    (-τ).IsNullNormalPair J F y p q ↔ τ.IsNullNormalPair J F y (-p) (-q) :=
  ⟨fun h ↦ ⟨isFutureNullNormal_neg_iff.1 h.left, isFutureNullNormal_neg_iff.1 h.right,
      by simpa using h.apply_eq⟩,
    fun h ↦ ⟨isFutureNullNormal_neg_iff.2 h.left, isFutureNullNormal_neg_iff.2 h.right,
      by simpa using h.apply_eq⟩⟩

namespace IsFutureNullNormal

theorem mem (hv : τ.IsFutureNullNormal J F y v) : v ∈ g.val.orthogonalNormalSpace J F y := hv.1

theorem apply_self (hv : τ.IsFutureNullNormal J F y v) : g (F y) v v = 0 := hv.2.1

theorem isFutureCausal (hv : τ.IsFutureNullNormal J F y v) : τ.IsFutureCausal v := hv.2.2

/-- Positive multiples of future-directed null normal vectors are future-directed null normal
vectors. -/
theorem smul {c : ℝ} (hc : 0 < c) (hv : τ.IsFutureNullNormal J F y v) :
    τ.IsFutureNullNormal J F y (c • v) :=
  ⟨Submodule.smul_mem _ _ hv.mem, by simp [hv.apply_self], hv.isFutureCausal.smul hc⟩

end IsFutureNullNormal

namespace IsNullNormalPair

/-- The two vectors of a normalized pair can be exchanged. -/
theorem symm (h : τ.IsNullNormalPair J F y p q) : τ.IsNullNormalPair J F y q p :=
  ⟨h.right, h.left, by rw [g.apply_comm, h.apply_eq]⟩

/-- A normalized pair stays normalized when its vectors are multiplied by `c > 0` and `c⁻¹`. -/
theorem smul {c : ℝ} (hc : 0 < c) (h : τ.IsNullNormalPair J F y p q) :
    τ.IsNullNormalPair J F y (c • p) (c⁻¹ • q) :=
  ⟨h.left.smul hc, h.right.smul (inv_pos.2 hc), by simp [h.apply_eq, hc.ne']⟩

/-- The sum of the two vectors of a normalized pair is future-directed timelike. -/
theorem isFutureTimelike_add (h : τ.IsNullNormalPair J F y p q) : τ.IsFutureTimelike (p + q) := by
  refine isFutureTimelike_iff.2 ⟨?_, h.left.isFutureCausal.add h.right.isFutureCausal⟩
  rw [LinearMap.BilinForm.isTimelike_iff]
  simp [h.left.apply_self, h.right.apply_self, h.apply_eq, g.apply_comm (F y) q p]

end IsNullNormalPair

section CodimTwo

variable (hdim : finrank ℝ E' + 2 = finrank ℝ E)
  (hpos : (g.val.inducedForm J F y).toQuadraticMap.PosDef)
include hdim hpos

variable (τ) in
/-- **Existence of a normalized pair of null normals** at a point where the induced form is positive
definite and the codimension is two. -/
theorem exists_isNullNormalPair : ∃ p q, τ.IsNullNormalPair J F y p q := by
  obtain ⟨t, ht, htt⟩ := exists_isFutureTimelike_mem hpos τ
  obtain ⟨p, q, hp, hq, hpq, htp, htq⟩ :=
    (isLorentzian_restrict_orthogonalNormalSpace hpos).exists_null_pair
      (finrank_orthogonalNormalSpace_eq_two hdim hpos).ge (t := ⟨t, ht⟩)
      (LinearMap.BilinForm.isTimelike_restrict.2 htt.isTimelike)
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    ContinuousLinearMap.toBilinForm_apply] at hp hq hpq htp htq
  rw [g.apply_comm] at htp htq
  exact ⟨p, q, ⟨p.property, hp, htt.isFutureCausal_iff_apply_self_nonpos.2 ⟨hp.le, htp⟩⟩,
    ⟨q.property, hq, htt.isFutureCausal_iff_apply_self_nonpos.2 ⟨hq.le, htq⟩⟩, hpq⟩

namespace IsNullNormalPair

variable (h : τ.IsNullNormalPair J F y p q)
include h

/-- The square of a normal vector in terms of its pairings with a normalized pair of null normals:
`g(w, w) = -g(p, w) g(q, w)`. -/
theorem apply_self_eq_neg_mul {w : TangentSpace I (F y)}
    (hw : w ∈ g.val.orthogonalNormalSpace J F y) :
    g (F y) w w = -(g (F y) p w * g (F y) q w) := by
  have hN := LinearMap.BilinForm.apply_mul_apply_self_of_null
    ((g.isLorentzian (F y)).isSymm.restrict (g.val.orthogonalNormalSpace J F y))
    (finrank_orthogonalNormalSpace_eq_two hdim hpos) (x := ⟨p, h.left.mem⟩)
    (y := ⟨q, h.right.mem⟩) (by simpa using h.left.apply_self) (by simpa using h.right.apply_self)
    (by simp [h.apply_eq]) ⟨w, hw⟩
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    ContinuousLinearMap.toBilinForm_apply, h.apply_eq] at hN
  linarith

/-- **The two future null rays.** The future-directed null normal vectors are the positive multiples
of the two vectors of a normalized pair. -/
theorem isFutureNullNormal_iff :
    τ.IsFutureNullNormal J F y v ↔ ∃ c : ℝ, 0 < c ∧ (v = c • p ∨ v = c • q) := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have ht := h.isFutureTimelike_add
    have hneg {w : TangentSpace I (F y)} (hw : τ.IsFutureNullNormal J F y w) :
        (g (F y)).toBilinForm.restrict (g.val.orthogonalNormalSpace J F y)
          ⟨p + q, add_mem h.left.mem h.right.mem⟩ ⟨w, hw.mem⟩ < 0 := by
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        ContinuousLinearMap.toBilinForm_apply, g.apply_comm]
      exact hw.isFutureCausal.apply_neg ht
    obtain ⟨c, hc, hcv⟩ := LinearMap.BilinForm.exists_pos_eq_smul_of_null
      ((g.isLorentzian (F y)).isSymm.restrict (g.val.orthogonalNormalSpace J F y))
      (finrank_orthogonalNormalSpace_eq_two hdim hpos) (x := ⟨p, h.left.mem⟩)
      (y := ⟨q, h.right.mem⟩) (t := ⟨p + q, add_mem h.left.mem h.right.mem⟩) (w := ⟨v, hv.mem⟩)
      (by simpa using h.left.apply_self) (by simpa using h.right.apply_self)
      (by simp [h.apply_eq]) (hneg h.left) (hneg h.right) (by simpa using hv.apply_self) (hneg hv)
    exact ⟨c, hc, hcv.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · rintro ⟨c, hc, rfl | rfl⟩
    exacts [h.left.smul hc, h.right.smul hc]

/-- **Uniqueness of normalized pairs of null normals**, up to multiplying one vector by `c > 0` and
the other by `c⁻¹`, and up to their order. -/
theorem exists_pos_eq_smul_or_eq_smul {p' q' : TangentSpace I (F y)}
    (h' : τ.IsNullNormalPair J F y p' q') :
    ∃ c : ℝ, 0 < c ∧ (p' = c • p ∧ q' = c⁻¹ • q ∨ p' = c • q ∧ q' = c⁻¹ • p) := by
  obtain ⟨c, hc, hp⟩ := (h.isFutureNullNormal_iff hdim hpos).1 h'.left
  obtain ⟨d, hd, hq⟩ := (h.isFutureNullNormal_iff hdim hpos).1 h'.right
  have h1 := h'.apply_eq
  have hqp : g (F y) q p = -2 := by rw [g.apply_comm, h.apply_eq]
  refine ⟨c, hc, ?_⟩
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    simp only [map_smul, smul_apply, smul_eq_mul, h.left.apply_self, h.right.apply_self, h.apply_eq,
      hqp, mul_zero, zero_eq_neg, OfNat.ofNat_ne_zero] at h1
  all_goals
    obtain rfl : d = c⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
    simp

end IsNullNormalPair

end CodimTwo

/-! ### Local fields of null normals -/

section Regularity

variable {m n : ℕ∞ω}

/-- Two normal vectors `u`, `w`, with `u` future-directed timelike and `w` not a multiple of it,
give a normalized pair of null normals by orthonormalization. -/
private theorem isNullNormalPair_of_orthonormalize {u w : TangentSpace I (F y)}
    (hu : u ∈ g.val.orthogonalNormalSpace J F y) (hw : w ∈ g.val.orthogonalNormalSpace J F y)
    (hut : τ.IsFutureTimelike u) {a d e : ℝ} (ha : a = -g (F y) u u) (hd : d = g (F y) u w)
    (he : e = g (F y) w w + d ^ 2 / a) (he0 : 0 < e) :
    τ.IsNullNormalPair J F y
      (((√a)⁻¹ + d / a * (√e)⁻¹) • u + (√e)⁻¹ • w)
      (((√a)⁻¹ - d / a * (√e)⁻¹) • u - (√e)⁻¹ • w) := by
  obtain ⟨hp, hq, hpq, hup, huq⟩ := hut.isTimelike.null_pair_of_orthonormalize
    (g.isLorentzian (F y)).isSymm ha hd he he0 rfl rfl
  simp only [ContinuousLinearMap.toBilinForm_apply] at hp hq hpq hup huq
  rw [g.apply_comm] at hup huq
  exact ⟨⟨add_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw), hp,
      hut.isFutureCausal_iff_apply_self_nonpos.2 ⟨hp.le, hup⟩⟩,
    ⟨sub_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw), hq,
      hut.isFutureCausal_iff_apply_self_nonpos.2 ⟨hq.le, huq⟩⟩, hpq⟩

/-- **Local fields of null normals.** Let `F` be `C^m` at `y` with nondegenerate induced form there,
and let `p`, `q` be a normalized pair of null normals at `y`. Then there are fields `P`, `Q`
along `F` with values `p`, `q` at `y` that form a normalized pair of null normals at every point
near `y` and are `C^n` at `y`, for a metric of class `C^k`, `n ≤ k` and `n + 1 ≤ m`. -/
theorem IsNullNormalPair.exists_contMDiffAt [IsManifold J 1 S] (h : τ.IsNullNormalPair J F y p q)
    (hF : ContMDiffAt J I m F y) (hnk : n ≤ k) (hnm : n + 1 ≤ m)
    (hnd : (g.val.inducedForm J F y).Nondegenerate) :
    ∃ P Q : (z : S) → TangentSpace I (F z), P y = p ∧ Q y = q ∧
      ContMDiffAt J I.tangent n (fun z ↦ TotalSpace.mk' E (F z) (P z)) y ∧
      ContMDiffAt J I.tangent n (fun z ↦ TotalSpace.mk' E (F z) (Q z)) y ∧
      ∀ᶠ z in 𝓝 y, τ.IsNullNormalPair J F z (P z) (Q z) := by
  have : FiniteDimensional ℝ E := (g.isLorentzian (F y)).finiteDimensional
  have hinv := ContMDiffNondegenerateMetric.isInvertible_inducedFormL_of_nondegenerate hnd
  -- Normal fields `U`, `W` with values `(p + q) / 2` and `(p - q) / 2` at `y`.
  obtain ⟨U, hUy, hU, hUn⟩ :=
    g.val.exists_contMDiffAt_eventually_mem_orthogonalNormalSpace J F hF hnk hnm hinv
      (Submodule.smul_mem _ (2⁻¹ : ℝ) (add_mem h.left.mem h.right.mem))
  obtain ⟨W, hWy, hW, hWn⟩ :=
    g.val.exists_contMDiffAt_eventually_mem_orthogonalNormalSpace J F hF hnk hnm hinv
      (Submodule.smul_mem _ (2⁻¹ : ℝ) (sub_mem h.left.mem h.right.mem))
  have hqp : g (F y) q p = -2 := by rw [g.apply_comm, h.apply_eq]
  let a (z : S) : ℝ := -g.val (F z) (U z) (U z)
  let d (z : S) : ℝ := g.val (F z) (U z) (W z)
  let e (z : S) : ℝ := g.val (F z) (W z) (W z) + d z ^ 2 / a z
  have hay : a y = 1 := by
    simp [a, hUy, h.left.apply_self, h.right.apply_self, h.apply_eq, hqp]; norm_num
  have hdy : d y = 0 := by
    simp [d, hUy, hWy, h.left.apply_self, h.right.apply_self, h.apply_eq, hqp]
  have hey : e y = 1 := by
    simp [e, hdy, hWy, h.left.apply_self, h.right.apply_self, h.apply_eq, hqp]; norm_num
  have ha : ContMDiffAt J 𝓘(ℝ) n a y :=
    (g.val.contMDiffAt_apply_along hnk hU hU).neg
  have hd : ContMDiffAt J 𝓘(ℝ) n d y := g.val.contMDiffAt_apply_along hnk hU hW
  have hda : ContMDiffAt J 𝓘(ℝ) n (fun z ↦ d z / a z) y := hd.div₀ ha (by simp [hay])
  have he : ContMDiffAt J 𝓘(ℝ) n e y :=
    (g.val.contMDiffAt_apply_along hnk hW hW).add ((hd.pow 2).div₀ ha (by simp [hay]))
  have hr {c : S → ℝ} (hc : ContMDiffAt J 𝓘(ℝ) n c y) (hcy : c y = 1) :
      ContMDiffAt J 𝓘(ℝ) n (fun z ↦ (√(c z))⁻¹) y := by
    have hs : ContDiffAt ℝ n (fun t : ℝ ↦ (√t)⁻¹) (c y) := by
      rw [hcy]
      exact (Real.contDiffAt_sqrt one_ne_zero).inv (by simp)
    exact hs.contMDiffAt.comp y hc
  have hW' := (hr he hey).smul_totalSpace hW
  refine ⟨fun z ↦ ((√(a z))⁻¹ + d z / a z * (√(e z))⁻¹) • U z + (√(e z))⁻¹ • W z,
    fun z ↦ ((√(a z))⁻¹ - d z / a z * (√(e z))⁻¹) • U z - (√(e z))⁻¹ • W z, ?_, ?_,
    (((hr ha hay).add (hda.mul (hr he hey))).smul_totalSpace hU).add_sectionAlong hW',
    (((hr ha hay).sub (hda.mul (hr he hey))).smul_totalSpace hU).sub_sectionAlong hW', ?_⟩
  · simp only [hay, hdy, hey, hUy, hWy, Real.sqrt_one]
    module
  · simp only [hay, hdy, hey, hUy, hWy, Real.sqrt_one]
    module
  · have hUt : ∀ᶠ z in 𝓝 y, τ.IsFutureTimelike (U z) :=
      hU.continuousAt.eventually_mem (τ.isOpen_setOf_isFutureTimelike.mem_nhds
        (by simpa only [mem_ofPred_eq, hUy] using
          h.isFutureTimelike_add.smul (inv_pos.2 two_pos)))
    filter_upwards [hUn, hWn, hUt,
      he.continuousAt.eventually_mem (Ioi_mem_nhds (hey ▸ zero_lt_one))] with z h1 h2 h3 h4
    exact isNullNormalPair_of_orthonormalize h1 h2 h3 (by simp [a]) (by simp [d]) (by simp [e]) h4

end Regularity

end TimeOrientation

end TauCeti.Manifold.LorentzianMetric
