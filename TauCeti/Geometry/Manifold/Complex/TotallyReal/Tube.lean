/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.TotallyReal.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import TauCeti.LinearAlgebra.TotallyReal.Frame

/-!
# The `J`-normal exponential tube of a totally real submanifold

Let `J` be an almost complex structure on a Riemannian manifold `M` and `ι : N → M` a totally real
embedding, so that `T_{ι y} M = dι (T_y N) ⊕ J dι (T_y N)` at every point. McDuff and Salamon
parametrize a neighbourhood of `L = ι (N)` by the **`J`-normal exponential**

`(y, v) ↦ exp_{ι y} (J dι_y v)`,

defined on the tangent bundle of `N` (`TauCeti.ContMDiffAlmostComplexStructure.normalExp`): a
tangent vector `v` of `L` is turned by `J` into a normal direction and followed along the geodesic
of the ambient metric. This is the tube in which the boundary primitive and the boundary
estimates for `J`-holomorphic curves with boundary on `L` are written.

* **The zero section.** For a `C¹` metric the tube sends the zero section to the submanifold,
  `exp_{ι y} (J dι_y 0) = ι y` (`TauCeti.ContMDiffAlmostComplexStructure.normalExp_zeroSection`).
* **Regularity.** For a `C¹` metric the domain contains the zero section. It is open for a `C²`
  metric and a `C¹` map `ι` on a boundaryless Hausdorff ambient manifold. For `1 ≤ m`, the tube
  is `C^m` there when `J` is `C^m` and both the metric and `ι` are `C^(m + 1)`
  (`TauCeti.ContMDiffAlmostComplexStructure.contMDiffOn_normalExp`).
* **The differential along the zero section.** In the splitting of the tangent space of the tangent
  bundle along its zero section, the differential of the tube at `(y, 0)` sends `(u, v)` to
  `dι_y u + J dι_y v`
  (`TauCeti.ContMDiffAlmostComplexStructure.mfderiv_normalExp_zeroSection_apply`).
  Since `dι_y (T_y N)` is maximal totally real, this is the bijective doubled frame
  (`TauCeti.IsMaximalTotallyReal.bijective_coprod`), so the differential is invertible
  (`TauCeti.ContMDiffAlmostComplexStructure.isInvertible_mfderiv_normalExp_zeroSection`).
* **Tube coordinates.** Suppose `M` and `N` are smooth finite-dimensional boundaryless manifolds,
  `M` is Hausdorff with a `C^(m + 1)` metric, `J` is `C^m` with `1 ≤ m` and `ι` is `C^(m + 1)`.
  For a maximal totally real map of half the ambient dimension, the candidate tube map is a
  `C^m` local diffeomorphism at every point of the zero section
  (`TauCeti.ContMDiffAlmostComplexStructure.isLocalDiffeomorphAt_normalExp_zeroSection`).
  If `M` is second countable, `N` nonempty and `ι` a totally real embedding, the map restricts
  to a `C^m` diffeomorphism from an open neighbourhood of the whole zero section onto an
  open neighbourhood of `L` inside any prescribed one
  (`TauCeti.ContMDiffAlmostComplexStructure.exists_partialDiffeomorph_normalExp_subset`). For a
  continuous fibre metric on `TN` this neighbourhood can be an open disc bundle of positive
  smooth radius
  (`TauCeti.ContMDiffAlmostComplexStructure.exists_partialDiffeomorph_normalExp_norm_lt_subset`).
  Neither compactness nor closedness of `L` is needed.
* **The orthogonal realization.** When the ambient metric makes `J dι (T N)` orthogonal to
  `dι (T N)`, as the metrics of
  `TauCeti.IsTotallyRealEmbedding.exists_contMDiffRiemannianMetric_compatible_totallyReal` do, the
  vector `J dι_y v` is the orthogonal representative of its normal class, and the tube is the
  normal exponential of the embedding read through the fibrewise isomorphism
  `v ↦ [J dι_y v]` from `T_y N` onto the normal space
  (`TauCeti.ContMDiffAlmostComplexStructure.normalExp_eq_smoothEmbedding_normalExp`,
  `TauCeti.IsMaximalTotallyRealMap.tangentEquivNormalSpace`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 4.3 (the boundary estimates, set up in the
  exponential tube of a totally real submanifold for a metric making `J T L` orthogonal to `T L`).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
-/

public noncomputable section

open Bundle Manifold Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Bundle InnerProductSpace

namespace TauCeti.ContMDiffAlmostComplexStructure

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞} (J : ContMDiffAlmostComplexStructure I n M) (ι : N → M)

/-! ### The tube map and its domain -/

section

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **`J`-normal exponential** of a map `ι : N → M`: the tangent vector `v` at `y` goes to
`exp_{ι y} (J dι_y v)`, the ambient exponential of its image under `J ∘ dι_y`. For a totally real
embedding the vectors `J dι_y v` span a complement of the tangent image, making this a candidate
tube parametrization. For the coordinate theorem, see
`TauCeti.ContMDiffAlmostComplexStructure.exists_partialDiffeomorph_normalExp_subset`.
Outside its natural domain
(`TauCeti.ContMDiffAlmostComplexStructure.normalExpDomain`) it takes the base point `ι y` as a junk
value, following `TauCeti.Manifold.riemannianExp`. -/
def normalExp (p : TangentBundle I' N) : M :=
  Manifold.riemannianExp I M (ι p.proj) (J (ι p.proj) (mfderiv I' I ι p.proj p.snd))

/-- The `J`-normal exponential is the ambient exponential of `J dι v`. -/
theorem normalExp_apply (p : TangentBundle I' N) :
    J.normalExp ι p =
      Manifold.riemannianExp I M (ι p.proj) (J (ι p.proj) (mfderiv I' I ι p.proj p.snd)) :=
  (rfl)

/-- The natural domain of the `J`-normal exponential: the tangent vectors `v` at `y` for which
`J dι_y v` lies in the domain of the ambient exponential at `ι y`. -/
def normalExpDomain : Set (TangentBundle I' N) :=
  {p | J (ι p.proj) (mfderiv I' I ι p.proj p.snd) ∈ Manifold.expDomain I M (ι p.proj)}

/-- Membership in the natural domain of the `J`-normal exponential. -/
@[simp]
theorem mem_normalExpDomain (p : TangentBundle I' N) :
    p ∈ J.normalExpDomain ι ↔
      J (ι p.proj) (mfderiv I' I ι p.proj p.snd) ∈ Manifold.expDomain I M (ι p.proj) :=
  Iff.rfl

/-- Outside the natural domain the tube returns the image of the base point. -/
@[simp] theorem normalExp_of_notMem_normalExpDomain {p : TangentBundle I' N}
    (hp : p ∉ J.normalExpDomain ι) : J.normalExp ι p = ι p.proj := by
  rw [normalExp_apply, Manifold.riemannianExp_of_notMem_expDomain
    (mt (J.mem_normalExpDomain ι p).mpr hp)]

/-- The zero section lies in the natural domain of the `J`-normal exponential. -/
theorem zeroSection_mem_normalExpDomain (y : N) :
    zeroSection F (TangentSpace I' (M := N)) y ∈ J.normalExpDomain ι := by
  simp only [mem_normalExpDomain, zeroSection_snd, map_zero, Manifold.zero_mem_expDomain]

/-- **The tube sends the zero section to the submanifold.** -/
@[simp]
theorem normalExp_zeroSection (y : N) :
    J.normalExp ι (zeroSection F (TangentSpace I' (M := N)) y) = ι y := by
  rw [normalExp_apply]
  exact Bundle.riemannianExp_fiberwise_zeroSection
    (fun y ↦ (J.toEndomorphism (ι y)).comp (mfderiv I' I ι y)) y

/-- The tube composed with the zero section is the map itself. -/
@[simp]
theorem normalExp_comp_zeroSection :
    J.normalExp ι ∘ zeroSection F (TangentSpace I' (M := N)) = ι :=
  funext (J.normalExp_zeroSection ι)

end

/-! ### Regularity -/

section Regularity

variable [IsManifold I' 1 N] {k : ℕ∞ω}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Turning the tangent vectors of `N` into vectors of `M` by `J ∘ dι` is `C^m` on the tangent
bundles when `J` is `C^m` and `ι` is `C^(m + 1)`. -/
private theorem contMDiff_apply_mfderiv {m : ℕ∞} (hmn : m ≤ n) (hι : ContMDiff I' I k ι)
    (hk : (m : ℕ∞ω) + 1 ≤ k) :
    ContMDiff I'.tangent I.tangent m (fun p : TangentBundle I' N ↦
      (⟨ι p.proj, J (ι p.proj) (mfderiv I' I ι p.proj p.snd)⟩ : TangentBundle I M)) :=
  J.contMDiff_apply hmn ((hι.of_le (le_self_add.trans hk)).comp
    (contMDiff_proj (TangentSpace I' (M := N)))) (hι.contMDiff_tangentMap hk)

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The tube inherits the regularity of the ambient exponential by composition with `J ∘ dι`
on the tangent bundle. -/
theorem contMDiffOn_normalExp_of_contMDiffOn_riemannianExp {m : ℕ∞}
    (he : ContMDiffOn I.tangent I m (fun z : TangentBundle I M ↦
      Manifold.riemannianExp I M z.proj z.snd) {z | z.snd ∈ Manifold.expDomain I M z.proj})
    (hmn : m ≤ n) (hι : ContMDiff I' I k ι) (hk : (m : ℕ∞ω) + 1 ≤ k) :
    ContMDiffOn I'.tangent I m (J.normalExp (I' := I') ι) (J.normalExpDomain ι) :=
  he.comp (J.contMDiff_apply_mfderiv ι hmn hι hk).contMDiffOn fun _ hp ↦ hp

variable [I.Boundaryless] [T2Space M]

variable [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] in
/-- The natural domain of the `J`-normal exponential of a `C^1` map is open. -/
theorem isOpen_normalExpDomain (hι : ContMDiff I' I k ι) (hk : 1 ≤ k) :
    IsOpen (J.normalExpDomain (I' := I') ι) :=
  Manifold.isOpen_setOfPred_mem_expDomain.preimage
    (J.contMDiff_apply_mfderiv ι (m := 0) zero_le hι (by simpa using hk)).continuous

variable [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {r : ℕ∞ω} [IsContMDiffRiemannianBundle I r E (fun x : M ↦ TangentSpace I x)]

/-- **Regularity of the tube.** For a C² metric the tube is continuous when `ι` is C¹. It is
`C^m` on its natural domain when `J` is `C^m` and both the metric and `ι` are `C^(m + 1)`. -/
theorem contMDiffOn_normalExp {m : ℕ∞} (hr : (m : ℕ∞ω) + 1 ≤ r)
    (hmn : m ≤ n) (hι : ContMDiff I' I k ι) (hk : (m : ℕ∞ω) + 1 ≤ k) :
    ContMDiffOn I'.tangent I m (J.normalExp (I' := I') ι) (J.normalExpDomain ι) := by
  refine J.contMDiffOn_normalExp_of_contMDiffOn_riemannianExp ι ?_ hmn hι hk
  by_cases hm : 1 ≤ m
  · exact Manifold.contMDiffOn_riemannianExp_tangentBundle_of_le (m := ∞) hm
      (by simp) hr
  · exact Manifold.contMDiffOn_one_riemannianExp_tangentBundle.of_le
      (by exact_mod_cast (le_of_not_ge hm))

end Regularity

/-! ### The differential along the zero section -/

section Differential

variable [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

variable [I.Boundaryless] [T2Space M] [IsManifold I' 1 N] {k : ℕ∞ω}

/-- **The differential of the tube along the zero section.** Under the splitting of the tangent
space of `TN` at `(y, 0)` into horizontal and vertical parts, the differential of the `J`-normal
exponential sends `(u, v)` to `dι_y u + J dι_y v`. -/
theorem mfderiv_normalExp_zeroSection_apply (hn : 1 ≤ n) (hι : ContMDiff I' I k ι)
    (hk : 1 + 1 ≤ k) (y : N) (u v : TangentSpace I' y) :
    mfderiv I'.tangent I (J.normalExp ι) (zeroSection F (TangentSpace I' (M := N)) y)
        ((Bundle.zeroSectionTangentEquiv (I := I') y).symm (u, v)) =
      mfderiv I' I ι y u + J (ι y) (mfderiv I' I ι y v) := by
  have hd : MDifferentiableAt I'.tangent I (J.normalExp ι)
      (zeroSection F (TangentSpace I' (M := N)) y) :=
    ((J.contMDiffOn_normalExp ι (r := 2) (by norm_num) hn hι (by exact_mod_cast hk)).contMDiffAt
      ((J.isOpen_normalExpDomain ι hι (le_trans (by norm_num) hk)).mem_nhds
        (J.zeroSection_mem_normalExpDomain ι y))).mdifferentiableAt one_ne_zero
  exact Bundle.mfderiv_riemannianExp_fiberwise_zeroSection_apply
    (fun y ↦ (J.toEndomorphism (ι y)).comp (mfderiv I' I ι y)) y hd u v

variable [FiniteDimensional ℝ F]

/-- **The differential of the tube is invertible along the zero section.** For a maximal totally
real map of half the ambient dimension the map `(u, v) ↦ dι_y u + J dι_y v` is bijective, since
the tangent image of `ι` is complementary to its `J`-image. No embedding is needed. -/
theorem isInvertible_mfderiv_normalExp_zeroSection (hn : 1 ≤ n) (hι : ContMDiff I' I k ι)
    (hJι : IsMaximalTotallyRealMap I' I J.almostComplexStructureAt ι)
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ E) (hk : 1 + 1 ≤ k) (y : N) :
    (mfderiv I'.tangent I (J.normalExp ι)
      (zeroSection F (TangentSpace I' (M := N)) y)).IsInvertible := by
  let D := mfderiv I'.tangent I (J.normalExp ι) (zeroSection F (TangentSpace I' (M := N)) y)
  let e := Bundle.zeroSectionTangentEquiv (I := I') (F := F) (V := TangentSpace I' (M := N)) y
  let A := (mfderiv I' I ι y).toLinearMap
  let Jy := (J.toEndomorphism (ι y)).toLinearMap
  have hD (w : TangentSpace I' y × TangentSpace I' y) :
      D (e.symm w) = A.coprod (Jy.comp A) w := by
    simpa [A, Jy] using
      J.mfderiv_normalExp_zeroSection_apply ι hn hι hk y w.1 w.2
  have hA : Injective A := hJι.mfderiv_injective hdim y
  have hbij := (hJι.isMaximalTotallyReal_range_mfderiv y).bijective_coprod hA
    ((J.injective (ι y)).comp hA)
  have hDbij : Bijective D := by
    have hcomp : (D : _ → _) = (A.coprod (Jy.comp A)) ∘ e := by
      funext w
      simpa using hD (e w)
    rw [hcomp]
    exact hbij.comp e.bijective
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap hDbij).toContinuousLinearEquiv, rfl⟩

end Differential

/-! ### Tube coordinates -/

section Coordinates

/-! For coordinates of order `m ≥ 1`, the metric needs only `m + 1` derivatives. -/

variable [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {r : ℕ∞ω} [IsContMDiffRiemannianBundle I r E (fun x : M ↦ TangentSpace I x)]

variable [FiniteDimensional ℝ F] [I.Boundaryless] [I'.Boundaryless] [T2Space M]
  [IsManifold I' ∞ N] {k : ℕ∞ω}

/-- **The tube is a local diffeomorphism along the zero section.** For a `C^m` almost complex
structure, `1 ≤ m`, and a `C^(m + 1)` maximal totally real map of half the ambient dimension, the
`J`-normal exponential is a `C^m` local diffeomorphism at every point of the zero section. No
embedding is needed. -/
theorem isLocalDiffeomorphAt_normalExp_zeroSection {m : ℕ∞}
    (hm : 1 ≤ m) (hr : (m : ℕ∞ω) + 1 ≤ r) (hmn : m ≤ n)
    (hι : ContMDiff I' I k ι)
    (hJι : IsMaximalTotallyRealMap I' I J.almostComplexStructureAt ι)
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ E) (hk : (m : ℕ∞ω) + 1 ≤ k) (y : N) :
    IsLocalDiffeomorphAt I'.tangent I m (J.normalExp ι)
      (zeroSection F (TangentSpace I' (M := N)) y) := by
  have : IsManifold I m M := .of_le (n := ∞) (by exact_mod_cast le_top)
  have hm' : (1 : ℕ∞ω) ≤ m := by exact_mod_cast hm
  have hk2 : (1 : ℕ∞ω) + 1 ≤ k := le_trans (by gcongr) hk
  obtain ⟨e, he⟩ := J.isInvertible_mfderiv_normalExp_zeroSection ι (hm.trans hmn) hι hJι hdim hk2 y
  exact isLocalDiffeomorphAt_of_mfderiv_eq (J.contMDiffOn_normalExp ι hr hmn hι hk)
    (J.isOpen_normalExpDomain ι hι (le_trans le_add_self hk2))
    (J.zeroSection_mem_normalExpDomain ι y) BoundarylessManifold.isInteriorPoint hm' he

/-- **Tube coordinates around a totally real submanifold.** For a `C^m` almost complex structure,
`1 ≤ m`, and a `C^(m + 1)` totally real embedding into a second countable manifold, the `J`-normal
exponential restricts to a `C^m` diffeomorphism from an open neighbourhood of the whole zero
section of `TN`, inside the natural domain, onto an open neighbourhood of `ι (N)` contained in any
prescribed open neighbourhood `O` of `ι (N)`. Neither compactness nor closedness of `ι (N)` is
needed. -/
theorem exists_partialDiffeomorph_normalExp_subset {m : ℕ∞} [SecondCountableTopology M]
    [Nonempty N]
    (hm : 1 ≤ m) (hr : (m : ℕ∞ω) + 1 ≤ r) (hmn : m ≤ n)
    (h : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι)
    (hk : (m : ℕ∞ω) + 1 ≤ k) {O : Set M} (hO : IsOpen O) (hιO : range ι ⊆ O) :
    ∃ Φ : PartialDiffeomorph I'.tangent I (TangentBundle I' N) M m,
      (∀ y, zeroSection F (TangentSpace I' (M := N)) y ∈ Φ.source) ∧
      Φ.source ⊆ J.normalExpDomain ι ∧ Φ.target ⊆ O ∧
      Φ.target = J.normalExp ι '' Φ.source ∧ ⇑Φ = J.normalExp ι := by
  have : T2Space N := h.isSmoothEmbedding.isEmbedding.t2Space
  have hk1 : (1 : ℕ∞ω) ≤ k := le_trans (le_trans (by exact_mod_cast hm) le_self_add) hk
  exact exists_partialDiffeomorph_near_zeroSection_of_isLocalDiffeomorphAt
    (J.isLocalDiffeomorphAt_normalExp_zeroSection ι hm hr hmn h.isSmoothEmbedding.contMDiff
      h.isMaximalTotallyRealMap h.two_mul_finrank hk)
    (J.isOpen_normalExpDomain ι h.isSmoothEmbedding.contMDiff hk1)
    (J.zeroSection_mem_normalExpDomain ι) hO (by rwa [J.normalExp_comp_zeroSection ι])
    (by rw [J.normalExp_comp_zeroSection ι]; exact h.isSmoothEmbedding.isEmbedding.isInducing)

/-- **Tube coordinates on a disc bundle.** For a continuous fibre metric on `TN`, there is a
positive smooth radius `r` on `N` such that the `J`-normal exponential restricts to a `C^m`
diffeomorphism from the open disc bundle `{v ∈ T_y N | ‖v‖ < r y}` onto an open neighbourhood of
`ι (N)` contained in any prescribed open neighbourhood `O` of `ι (N)`. Here `J` is `C^m`, `1 ≤ m`,
and `ι` is a `C^(m + 1)` totally real embedding into a second countable manifold. -/
theorem exists_partialDiffeomorph_normalExp_norm_lt_subset {m : ℕ∞} [SecondCountableTopology M]
    [Nonempty N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace I' y)]
    (hm : 1 ≤ m) (hr : (m : ℕ∞ω) + 1 ≤ r) (hmn : m ≤ n)
    (h : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι)
    (hk : (m : ℕ∞ω) + 1 ≤ k) {O : Set M} (hO : IsOpen O) (hιO : range ι ⊆ O) :
    ∃ (Φ : PartialDiffeomorph I'.tangent I (TangentBundle I' N) M m)
        (r : C^∞⟮I', N; 𝓘(ℝ), ℝ⟯),
      ⇑Φ = J.normalExp ι ∧ (∀ y, 0 < r y) ∧
      Φ.source = {p : TangentBundle I' N | ‖p.snd‖ < r p.proj} ∧ Φ.target ⊆ O := by
  have : T2Space N := h.isSmoothEmbedding.isEmbedding.t2Space
  have : SecondCountableTopology N :=
    h.isSmoothEmbedding.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace H' := I'.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H' N
  obtain ⟨Φ₀, hzero, -, hΦ₀O, -, hΦ₀⟩ :=
    J.exists_partialDiffeomorph_normalExp_subset ι hm hr hmn h hk hO hιO
  obtain ⟨Φ, r, hΦ, hr, hsource, htarget⟩ :=
    Φ₀.exists_source_eq_norm_lt_bundle (I := I') (n := ⊤) hzero
  exact ⟨Φ, r, hΦ.trans hΦ₀, hr, hsource, htarget.trans hΦ₀O⟩

end Coordinates

/-! ### The orthogonal realization -/

section Orthogonal

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {k : ℕ∞ω}

/-- **The tube is the orthogonal normal exponential.** Suppose the metric of `M` makes `J df (T N)`
orthogonal to the tangent image `df (T N)` of an embedding `f`, as the metrics of
`TauCeti.IsTotallyRealEmbedding.exists_contMDiffRiemannianMetric_compatible_totallyReal` do. Then
`J df_y v` is the orthogonal representative of its normal class, and the `J`-normal exponential of
`v` is the normal exponential of the embedding at the normal class `[J df_y v]`. -/
theorem normalExp_eq_smoothEmbedding_normalExp {P : Type*} (f : SmoothEmbedding I' I k N M)
    (hk : k ≠ 0)
    (horth : ∀ y (u v : TangentSpace I' y),
      ⟪mfderiv I' I f y u, J (f y) (mfderiv I' I f y v)⟫_ℝ = 0)
    (p : TangentBundle I' N) :
    J.normalExp f p = f.normalExp (P := P) hk
      ⟨p.proj, f.isImmersion.normalClass p.proj hk
        (J (f p.proj) (mfderiv I' I f p.proj p.snd))⟩ := by
  have hmem : J (f p.proj) (mfderiv I' I f p.proj p.snd) ∈
      (f.isImmersion.tangentRange p.proj hk)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    exact horth p.proj u p.snd
  rw [normalExp_apply, ← f.normalExp_normalClass_orthogonal hk p.proj ⟨_, hmem⟩]

end Orthogonal

end TauCeti.ContMDiffAlmostComplexStructure
