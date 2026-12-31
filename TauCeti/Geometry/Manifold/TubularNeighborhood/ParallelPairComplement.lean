/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup
public import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-!
# The marked local complement of two parallel normal slices

The complement is taken inside the image of a supplied product tube. Its normal factor
is the plane with two labelled points removed; affine normalization preserves orientation.
Both normal circles start at their midpoint. Filling one slice retains the other positive
meridian and contracts the erased circle inside its disk, without crossing the retained slice.

The geometric target is SurfacesInFourManifolds §4.2. The based product computation and
positive generators follow Hatcher, Algebraic Topology, Proposition 1.12 (p.34),
Theorem 1.7 (pp.29–31), and Theorem 1.20 and Example 1.21 (pp.43–44).
All group computations use the landed product, peripheral-loop and circle APIs.
-/

public section

noncomputable section

open Set Metric

namespace TauCeti.ParallelPairComplement

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- The actual local complement of the normal slices labelled by `S`. -/
def tubeComplement (τ : B × ℂ → X) (S : Set ℂ) : Set X :=
  range τ \ τ '' (univ ×ˢ S)

/-- A tube point avoids the labelled slices exactly when its normal coordinate does. -/
theorem mem_tubeComplement_iff (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (S : Set ℂ) (b : B) (z : ℂ) :
    τ (b, z) ∈ tubeComplement τ S ↔ z ∉ S := by
  constructor
  · intro h hz
    exact h.2 ⟨(b, z), ⟨mem_univ _, hz⟩, rfl⟩
  · intro hz
    refine ⟨⟨(b, z), rfl⟩, ?_⟩
    rintro ⟨⟨b', z'⟩, h, he⟩
    have e := hτ.injective he
    exact hz (congrArg Prod.snd e ▸ h.2)

/-- The range coordinate of an actual tube-complement point. -/
def tubePreimage (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ) (S : Set ℂ)
    (x : tubeComplement τ S) : B × ℂ :=
  hτ.toHomeomorph.symm ⟨x, x.property.1⟩

/-- The coordinate inverse returns the given actual point. -/
theorem tubePreimage_spec (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (S : Set ℂ) (x : tubeComplement τ S) : τ (tubePreimage τ hτ S x) = x :=
  congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply ⟨x, x.property.1⟩)

/-- The actual chart for a complement inside the supplied tube. -/
def tubeChart (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ) (S : Set ℂ) :
    B × ↥Sᶜ ≃ₜ tubeComplement τ S where
  toFun a := ⟨τ (a.1, a.2), (mem_tubeComplement_iff τ hτ S _ _).2 a.2.property⟩
  invFun x :=
    ( (tubePreimage τ hτ S x).1,
      ⟨(tubePreimage τ hτ S x).2, by
        apply (mem_tubeComplement_iff τ hτ S _ _).1
        rw [tubePreimage_spec]
        exact x.property⟩ )
  left_inv a := by
    apply Prod.ext
    · exact congrArg Prod.fst (hτ.toHomeomorph.symm_apply_apply (a.1, a.2))
    · exact Subtype.ext (congrArg Prod.snd
        (hτ.toHomeomorph.symm_apply_apply (a.1, a.2)))
  right_inv x := Subtype.ext (tubePreimage_spec τ hτ S x)
  continuous_toFun := (hτ.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have h : Continuous (tubePreimage τ hτ S) :=
      hτ.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact h.fst.prodMk (h.snd.subtype_mk _)

/-- The chart is the original tube map on actual normal coordinates. -/
@[simp]
theorem tubeChart_apply (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ) (S : Set ℂ)
    (a : B × ↥Sᶜ) : (tubeChart τ hτ S a : X) = τ (a.1, a.2) := rfl

/-- Removing two labelled points in the normal plane. -/
abbrev pairPlane (p q : ℂ) := ↥({p, q} : Set ℂ)ᶜ

/-- The full affine homeomorphism is needed when one removed point is filled back in. -/
def affinePlane (p q : ℂ) (hpq : p ≠ q) : ℂ ≃ₜ ℂ :=
  (Homeomorph.smulOfNeZero (q - p) (sub_ne_zero.mpr hpq.symm) : ℂ ≃ₜ ℂ).trans
    (Homeomorph.addLeft p)

/-- Complex affine normalization, preserving the labels zero and one. -/
def normalAffine (p q : ℂ) (hpq : p ≠ q) :
    ThricePuncturedSphere ≃ₜ pairPlane p q :=
  let e := affinePlane p q hpq
  e.subtype fun z => by
    change (z ≠ 0 ∧ z ≠ 1) ↔ e z ∈ ({p, q} : Set ℂ)ᶜ
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    have h0 : e 0 = p := by simp [e, affinePlane, smul_eq_mul]
    have h1 : e 1 = q := by simp [e, affinePlane, smul_eq_mul]
    rw [← h0, ← h1]
    exact and_congr (not_congr e.injective.eq_iff.symm)
      (not_congr e.injective.eq_iff.symm)

/-- Normalization sends the common basepoint to the actual midpoint. -/
theorem normalAffine_basePt (p q : ℂ) (hpq : p ≠ q) :
    (normalAffine p q hpq ThricePuncturedSphere.basePt : ℂ) = (p + q) / 2 := by
  change p + (q - p) * (1 / 2) = _
  ring

/-- The product chart with a normalized, twice punctured normal factor. -/
def pairChart (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) : B × ThricePuncturedSphere ≃ₜ tubeComplement τ {p, q} :=
  ((Homeomorph.refl B).prodCongr (normalAffine p q hpq)).trans (tubeChart τ hτ {p, q})

/-- The actual midpoint basepoint in the two-slice complement. -/
def pairBasepoint (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) : tubeComplement τ {p, q} :=
  pairChart τ hτ p q hpq (b₀, ThricePuncturedSphere.basePt)

/-- The chosen basepoint is the image of the geometric midpoint, without a connecting path. -/
@[simp]
theorem coe_pairBasepoint (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) :
    (pairBasepoint τ hτ p q hpq b₀ : X) = τ (b₀, (p + q) / 2) := by
  simp only [pairBasepoint, pairChart, Homeomorph.trans_apply, Homeomorph.prodCongr_apply,
    Homeomorph.refl_apply, tubeChart_apply, normalAffine_basePt]

/-- The first marked meridian is the actual positive normal circle about `p`. -/
def meridian0 (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) :
    Path (pairBasepoint τ hτ p q hpq b₀) (pairBasepoint τ hτ p q hpq b₀) :=
  ((Path.refl b₀).prod ThricePuncturedSphere.γ0).map (pairChart τ hτ p q hpq).continuous

/-- The second marked meridian is the actual positive normal circle about `q`. -/
def meridian1 (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) :
    Path (pairBasepoint τ hτ p q hpq b₀) (pairBasepoint τ hτ p q hpq b₀) :=
  ((Path.refl b₀).prod ThricePuncturedSphere.γ1).map (pairChart τ hτ p q hpq).continuous

/-- Literal counterclockwise parametrization of the first circle. -/
theorem coe_meridian0 (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (t : unitInterval) :
    (meridian0 τ hτ p q hpq b₀ t : X) =
      τ (b₀, p + (q - p) / 2 * Complex.exp (2 * Real.pi * Complex.I * t)) := by
  change τ (b₀, p + (q - p) * (ThricePuncturedSphere.γ0 t : ℂ)) = _
  rw [ThricePuncturedSphere.coe_γ0_eq_exp]
  congr 1
  apply Prod.ext rfl
  ring

/-- Literal counterclockwise parametrization of the second circle; its phase starts at π. -/
theorem coe_meridian1 (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (t : unitInterval) :
    (meridian1 τ hτ p q hpq b₀ t : X) =
      τ (b₀, q - (q - p) / 2 * Complex.exp (2 * Real.pi * Complex.I * t)) := by
  change τ (b₀, p + (q - p) * (ThricePuncturedSphere.γ1 t : ℂ)) = _
  rw [ThricePuncturedSphere.coe_γ1_eq_exp]
  congr 1
  apply Prod.ext rfl
  ring

/-- The actual core-direction loop holds the normal coordinate at the midpoint. -/
def coreLoop (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) {b₀ : B} (γ : Path b₀ b₀) :
    Path (pairBasepoint τ hτ p q hpq b₀) (pairBasepoint τ hτ p q hpq b₀) :=
  (γ.prod (Path.refl ThricePuncturedSphere.basePt)).map (pairChart τ hτ p q hpq).continuous

/-- The marked coordinates of the actual local complement. No connectedness assumption is needed. -/
def pairCoordinates (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) :
    FundamentalGroup (tubeComplement τ {p, q}) (pairBasepoint τ hτ p q hpq b₀) ≃*
      FundamentalGroup B b₀ × FreeGroup (Fin 2) :=
  (FundamentalGroup.homeomorphMulEquiv (pairChart τ hτ p q hpq)
    (b₀, ThricePuncturedSphere.basePt)).symm.trans
    ((FundamentalGroup.prodMulEquiv b₀ ThricePuncturedSphere.basePt).trans
      (MulEquiv.prodCongr (MulEquiv.refl _)
        ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup))

/-- Coordinates of any actual loop obtained from the normalized product chart. -/
theorem pairCoordinates_chart_loop (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) {b₀ : B}
    (γ : Path (b₀, ThricePuncturedSphere.basePt) (b₀, ThricePuncturedSphere.basePt)) :
    pairCoordinates τ hτ p q hpq b₀
      (FundamentalGroup.fromPath (.mk (γ.map (pairChart τ hτ p q hpq).continuous))) =
      (FundamentalGroup.fromPath (.mk (γ.map continuous_fst)),
        ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup
          (FundamentalGroup.fromPath (.mk (γ.map continuous_snd)))) := by
  rw [← FundamentalGroup.map_fromPath]
  change ((FundamentalGroup.homeomorphMulEquiv _ _).symm.trans _) _ = _
  rw [MulEquiv.trans_apply, ← FundamentalGroup.homeomorphMulEquiv_apply,
    FundamentalGroup.mapOfEq_rfl, MulEquiv.symm_apply_apply]
  simp only [MulEquiv.trans_apply, MulEquiv.prodCongr_apply, MulEquiv.refl_apply,
    FundamentalGroup.prodMulEquiv_apply, FundamentalGroup.map_fromPath]

/-- The first literal positive circle has the first labelled free generator as its mark. -/
theorem pairCoordinates_meridian0 (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) :
    pairCoordinates τ hτ p q hpq b₀ (FundamentalGroup.fromPath
      (.mk (meridian0 τ hτ p q hpq b₀))) = (1, FreeGroup.of 0) := by
  rw [meridian0, pairCoordinates_chart_loop]
  have hfst : (((Path.refl b₀).prod ThricePuncturedSphere.γ0).map continuous_fst) =
      Path.refl b₀ := by ext t; rfl
  have hsnd : (((Path.refl b₀).prod ThricePuncturedSphere.γ0).map continuous_snd) =
      ThricePuncturedSphere.γ0 := by ext t; rfl
  rw [hfst, hsnd]
  simp [← ThricePuncturedSphere.periph0_def]

/-- The second literal positive circle has the second labelled free generator as its mark. -/
theorem pairCoordinates_meridian1 (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) :
    pairCoordinates τ hτ p q hpq b₀ (FundamentalGroup.fromPath
      (.mk (meridian1 τ hτ p q hpq b₀))) = (1, FreeGroup.of 1) := by
  rw [meridian1, pairCoordinates_chart_loop]
  have hfst : (((Path.refl b₀).prod ThricePuncturedSphere.γ1).map continuous_fst) =
      Path.refl b₀ := by ext t; rfl
  have hsnd : (((Path.refl b₀).prod ThricePuncturedSphere.γ1).map continuous_snd) =
      ThricePuncturedSphere.γ1 := by ext t; rfl
  rw [hfst, hsnd]
  simp [← ThricePuncturedSphere.periph1_def]

/-- A core-direction loop gives its original core class and a trivial normal word. -/
theorem pairCoordinates_coreLoop (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) {b₀ : B} (γ : Path b₀ b₀) :
    pairCoordinates τ hτ p q hpq b₀ (FundamentalGroup.fromPath
      (.mk (coreLoop τ hτ p q hpq γ))) = (FundamentalGroup.fromPath (.mk γ), 1) := by
  rw [coreLoop, pairCoordinates_chart_loop]
  have hfst : ((γ.prod (Path.refl ThricePuncturedSphere.basePt)).map continuous_fst) =
      γ := by ext t; rfl
  have hsnd : ((γ.prod (Path.refl ThricePuncturedSphere.basePt)).map continuous_snd) =
      Path.refl ThricePuncturedSphere.basePt := by ext t; rfl
  simp [hfst, hsnd]

/-- Retaining one marked normal generator gives its exponent, including negative powers. -/
def retainedExponent (i : Fin 2) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun j => if j = i then Multiplicative.ofAdd 1 else 1

/-- The retained mark has exponent one and the filled mark has exponent zero. -/
@[simp]
theorem retainedExponent_of (i j : Fin 2) :
    retainedExponent i (FreeGroup.of j) = if j = i then Multiplicative.ofAdd 1 else 1 :=
  FreeGroup.lift_apply_of _ _

/-- The requested coordinate homomorphism fixes the entire, possibly nonabelian, core group. -/
def fillCoordinates (b₀ : B) (i : Fin 2) :
    FundamentalGroup B b₀ × FreeGroup (Fin 2) →*
      FundamentalGroup B b₀ × Multiplicative ℤ :=
  (MonoidHom.id _).prodMap (retainedExponent i)

/-- The normalized labelled normal point. -/
def normalPoint (i : Fin 2) : ℂ := if i = 0 then 0 else 1

/-- The other, filled-in, normal point. -/
def erasedPoint (i : Fin 2) : ℂ := if i = 0 then 1 else 0

/-- The actual normalized inclusion retaining the point labelled by `i`. -/
def normalFill (i : Fin 2) : C(ThricePuncturedSphere, ↥({normalPoint i} : Set ℂ)ᶜ) where
  toFun z := ⟨z, by
    fin_cases i
    · simpa [normalPoint] using z.property.1
    · simpa [normalPoint] using z.property.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The erased positive circle, still written in the actual twice-punctured plane. -/
def erasedLoop (i : Fin 2) :
    Path ThricePuncturedSphere.basePt ThricePuncturedSphere.basePt :=
  if i = 0 then ThricePuncturedSphere.γ1 else ThricePuncturedSphere.γ0

/-- The surviving positive circle, with its original phase at the common midpoint. -/
def retainedLoop (i : Fin 2) :
    Path ThricePuncturedSphere.basePt ThricePuncturedSphere.basePt :=
  if i = 0 then ThricePuncturedSphere.γ0 else ThricePuncturedSphere.γ1

/-- The entire erased circle lies in its own closed disk of radius one half. -/
theorem erasedLoop_mem_closedBall (i : Fin 2) (t : unitInterval) :
    (erasedLoop i t : ℂ) ∈ closedBall (erasedPoint i) (1 / 2) := by
  fin_cases i
  · simp only [erasedLoop, erasedPoint, if_pos rfl, mem_closedBall, dist_eq_norm]
    rw [ThricePuncturedSphere.norm_coe_γ1_sub_one]
  · simp only [erasedLoop, erasedPoint, Fin.one_ne_zero, if_false, mem_closedBall,
      dist_eq_norm, sub_zero]
    rw [ThricePuncturedSphere.norm_coe_γ0]

/-- The common basepoint belongs to both erased-circle disks. -/
theorem midpoint_mem_erased_disk (i : Fin 2) :
    (ThricePuncturedSphere.basePt : ℂ) ∈ closedBall (erasedPoint i) (1 / 2) := by
  fin_cases i <;> norm_num [erasedPoint, ThricePuncturedSphere.coe_basePt, dist_eq_norm]

/-- The retained point is outside the closed disk used for contraction. -/
theorem normalPoint_not_mem_erased_disk (i : Fin 2) :
    normalPoint i ∉ closedBall (erasedPoint i) (1 / 2) := by
  fin_cases i <;> norm_num [normalPoint, erasedPoint, dist_eq_norm]

/-- The literal straight-line contraction remains in the erased disk at every time. -/
theorem erasedDisk_contraction_mem (i : Fin 2) (s t : unitInterval) :
    (1 - (s : ℝ)) • (erasedLoop i t : ℂ) + (s : ℝ) •
      (ThricePuncturedSphere.basePt : ℂ) ∈ closedBall (erasedPoint i) (1 / 2) :=
  (convex_closedBall (erasedPoint i) (1 / 2)) (erasedLoop_mem_closedBall i t)
    (midpoint_mem_erased_disk i) (sub_nonneg.mpr s.property.2) s.property.1 (by ring)

/-- A based contraction of the erased circle in the single-puncture complement.
Both path endpoints remain the midpoint throughout the contraction. -/
def erasedContraction (i : Fin 2) :
    Path.Homotopy ((erasedLoop i).map (normalFill i).continuous)
      (Path.refl (normalFill i ThricePuncturedSphere.basePt)) where
  toFun a := ⟨(1 - (a.1 : ℝ)) • (erasedLoop i a.2 : ℂ) + (a.1 : ℝ) •
    (ThricePuncturedSphere.basePt : ℂ), by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      apply normalPoint_not_mem_erased_disk i
      rw [← h]
      exact erasedDisk_contraction_mem i a.1 a.2⟩
  continuous_toFun := by fun_prop
  map_zero_left t := by apply Subtype.ext; simp [normalFill]
  map_one_left t := by apply Subtype.ext; simp [normalFill]
  prop' s t ht := by
    rcases ht with ht | ht
    · subst t
      apply Subtype.ext
      simp only [Path.source, Path.map_coe, Function.comp_apply, normalFill]
      rw [← add_smul]
      simp
    · rw [mem_singleton_iff] at ht
      subst t
      apply Subtype.ext
      simp only [Path.target, Path.map_coe, Function.comp_apply, normalFill]
      rw [← add_smul]
      simp

/-- The actual normalized fill-in inclusion kills the erased loop class. -/
theorem normalFill_erasedLoop (i : Fin 2) :
    FundamentalGroup.map (normalFill i) ThricePuncturedSphere.basePt
      (FundamentalGroup.fromPath (.mk (erasedLoop i))) = 1 := by
  rw [FundamentalGroup.map_fromPath, FundamentalGroup.fromPath_mk_eq_one_iff]
  exact ⟨erasedContraction i⟩

/-- The ordinary punctured-plane degree coordinates at any actual basepoint. -/
def singleDegree (r : ℂ) (z : ↥({r} : Set ℂ)ᶜ) :
    FundamentalGroup ↥({r} : Set ℂ)ᶜ z ≃* Multiplicative ℤ :=
  let e := Homeomorph.setCongr (compl_eq_univ_sdiff ({r} : Set ℂ))
  (FundamentalGroup.homeomorphMulEquiv e z).trans
    ((MulEquiv.ofBijective (FundamentalGroup.map (r.directionFrom univ) (e z))
      ((starConvex_univ r).fundamentalGroup_map_directionFrom_bijective one_pos
        (subset_univ _) (e z))).trans (Circle.fundamentalGroupMulEquiv _))

/-- The coordinates of a single-puncture loop are the degree of its actual normal direction. -/
theorem singleDegree_fromPath (r : ℂ) (z : ↥({r} : Set ℂ)ᶜ) (γ : Path z z) :
    singleDegree r z (FundamentalGroup.fromPath (.mk γ)) =
      Multiplicative.ofAdd (Circle.degree
        ((γ.map (Homeomorph.setCongr (compl_eq_univ_sdiff ({r} : Set ℂ))).continuous).map
          (r.directionFrom univ).continuous)) := by
  simp only [singleDegree, MulEquiv.trans_apply, FundamentalGroup.homeomorphMulEquiv_apply,
    FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_fromPath, MulEquiv.ofBijective_apply,
    Circle.fundamentalGroupMulEquiv_fromPath]

/-- The surviving literal counterclockwise meridian has positive integer degree one. -/
theorem singleDegree_retainedLoop (i : Fin 2) :
    singleDegree (normalPoint i) (normalFill i ThricePuncturedSphere.basePt)
      (FundamentalGroup.map (normalFill i) ThricePuncturedSphere.basePt
        (FundamentalGroup.fromPath (.mk (retainedLoop i)))) = Multiplicative.ofAdd 1 := by
  rw [FundamentalGroup.map_fromPath, singleDegree_fromPath]
  apply congrArg Multiplicative.ofAdd
  fin_cases i
  · exact Complex.degree_map_directionFrom_of_eq_circleMap (p := 0) (r := 1 / 2) (φ := 0) _
      (fun t => by simpa only [zero_add] using ThricePuncturedSphere.coe_γ0 t)
  · exact Complex.degree_map_directionFrom_of_eq_circleMap (p := 1) (r := -(1 / 2)) (φ := 0) _
      (fun t => by simpa only [zero_add] using ThricePuncturedSphere.coe_γ1 t)

/-- The erased meridian has degree zero under the same canonical coordinates. -/
theorem singleDegree_erasedLoop (i : Fin 2) :
    singleDegree (normalPoint i) (normalFill i ThricePuncturedSphere.basePt)
      (FundamentalGroup.map (normalFill i) ThricePuncturedSphere.basePt
        (FundamentalGroup.fromPath (.mk (erasedLoop i)))) = 1 := by
  rw [normalFill_erasedLoop, map_one]

/-- The coordinate homomorphism of the normalized fill-in map. -/
def normalFillCoordinates (i : Fin 2) :
    FundamentalGroup ThricePuncturedSphere ThricePuncturedSphere.basePt →* Multiplicative ℤ :=
  (singleDegree (normalPoint i) (normalFill i ThricePuncturedSphere.basePt)).toMonoidHom.comp
    (FundamentalGroup.map (normalFill i) ThricePuncturedSphere.basePt)

/-- The normalized fill-in map is exactly the projection onto the retained free generator. -/
theorem normalFillCoordinates_eq (i : Fin 2) :
    normalFillCoordinates i = (retainedExponent i).comp
      ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup.toMonoidHom := by
  apply ThricePuncturedSphere.fundamentalGroup_hom_ext
  · fin_cases i
    · simpa [normalFillCoordinates, retainedLoop, retainedExponent,
        ThricePuncturedSphere.periph0_def] using singleDegree_retainedLoop 0
    · simpa [normalFillCoordinates, erasedLoop, retainedExponent,
        ThricePuncturedSphere.periph0_def] using singleDegree_erasedLoop 1
  · fin_cases i
    · simpa [normalFillCoordinates, erasedLoop, retainedExponent,
        ThricePuncturedSphere.periph1_def] using singleDegree_erasedLoop 0
    · simpa [normalFillCoordinates, retainedLoop, retainedExponent,
        ThricePuncturedSphere.periph1_def] using singleDegree_retainedLoop 1

/-- The retained actual slice label. -/
def retainedPoint (p q : ℂ) (i : Fin 2) : ℂ := if i = 0 then p else q

/-- The full normalization respects both labelled points. -/
theorem affinePlane_normalPoint (p q : ℂ) (hpq : p ≠ q) (i : Fin 2) :
    affinePlane p q hpq (normalPoint i) = retainedPoint p q i := by
  fin_cases i <;> simp [affinePlane, normalPoint, retainedPoint, smul_eq_mul]

/-- The full normalization restricts to either actual single-puncture normal plane. -/
def singleAffine (p q : ℂ) (hpq : p ≠ q) (i : Fin 2) :
    ↥({normalPoint i} : Set ℂ)ᶜ ≃ₜ ↥({retainedPoint p q i} : Set ℂ)ᶜ :=
  (affinePlane p q hpq).subtype fun z => by
    simp only [mem_compl_iff, mem_singleton_iff]
    rw [← affinePlane_normalPoint p q hpq i]
    exact not_congr (affinePlane p q hpq).injective.eq_iff.symm

/-- The normalized product coordinates on either actual single-slice complement. -/
def singleChart (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (i : Fin 2) :
    B × ↥({normalPoint i} : Set ℂ)ᶜ ≃ₜ tubeComplement τ {retainedPoint p q i} :=
  ((Homeomorph.refl B).prodCongr (singleAffine p q hpq i)).trans
    (tubeChart τ hτ {retainedPoint p q i})

/-- The actual inclusion filling the other slice and retaining the slice labelled by `i`. -/
def fillIn (τ : B × ℂ → X) (p q : ℂ) (i : Fin 2) :
    C(tubeComplement τ {p, q}, tubeComplement τ {retainedPoint p q i}) :=
  ContinuousMap.inclusion (by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro h
    apply hx.2
    apply image_mono (prod_mono (Subset.refl _) ?_) h
    fin_cases i <;> simp [retainedPoint])

/-- The single-complement basepoint is the same actual geometric midpoint. -/
def singleBasepoint (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) :
    tubeComplement τ {retainedPoint p q i} :=
  singleChart τ hτ p q hpq i (b₀, normalFill i ThricePuncturedSphere.basePt)

/-- Normalized product inclusions commute with the two actual geometric charts. -/
theorem fillIn_pairChart (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (i : Fin 2) (a : B × ThricePuncturedSphere) :
    fillIn τ p q i (pairChart τ hτ p q hpq a) =
      singleChart τ hτ p q hpq i (a.1, normalFill i a.2) := by
  apply Subtype.ext
  rfl

/-- Filling either slice preserves the actual midpoint basepoint exactly. -/
theorem fillIn_basepoint (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) :
    fillIn τ p q i (pairBasepoint τ hτ p q hpq b₀) =
      singleBasepoint τ hτ p q hpq b₀ i :=
  fillIn_pairChart τ hτ p q hpq i (b₀, ThricePuncturedSphere.basePt)

/-- Canonical core and positive winding coordinates of either actual single-slice complement. -/
def singleCoordinates (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) :
    FundamentalGroup (tubeComplement τ {retainedPoint p q i})
      (singleBasepoint τ hτ p q hpq b₀ i) ≃*
      FundamentalGroup B b₀ × Multiplicative ℤ :=
  (FundamentalGroup.homeomorphMulEquiv (singleChart τ hτ p q hpq i)
    (b₀, normalFill i ThricePuncturedSphere.basePt)).symm.trans
    ((FundamentalGroup.prodMulEquiv b₀ (normalFill i ThricePuncturedSphere.basePt)).trans
      (MulEquiv.prodCongr (MulEquiv.refl _)
        (singleDegree (normalPoint i) (normalFill i ThricePuncturedSphere.basePt))))

/-- Reading any chart loop in the actual single-complement coordinates. -/
theorem singleCoordinates_chart_loop (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2)
    (γ : Path (b₀, normalFill i ThricePuncturedSphere.basePt)
      (b₀, normalFill i ThricePuncturedSphere.basePt)) :
    singleCoordinates τ hτ p q hpq b₀ i (FundamentalGroup.fromPath
      (.mk (γ.map (singleChart τ hτ p q hpq i).continuous))) =
      (FundamentalGroup.fromPath (.mk (γ.map continuous_fst)),
        singleDegree (normalPoint i) (normalFill i ThricePuncturedSphere.basePt)
          (FundamentalGroup.fromPath (.mk (γ.map continuous_snd)))) := by
  rw [← FundamentalGroup.map_fromPath]
  change ((FundamentalGroup.homeomorphMulEquiv _ _).symm.trans _) _ = _
  rw [MulEquiv.trans_apply, ← FundamentalGroup.homeomorphMulEquiv_apply,
    FundamentalGroup.mapOfEq_rfl, MulEquiv.symm_apply_apply]
  simp only [MulEquiv.trans_apply, MulEquiv.prodCongr_apply, MulEquiv.refl_apply,
    FundamentalGroup.prodMulEquiv_apply, FundamentalGroup.map_fromPath]

/-- The normalized product map induced by either fill-in inclusion. -/
def normalProductFill (i : Fin 2) :
    C(B × ThricePuncturedSphere, B × ↥({normalPoint i} : Set ℂ)ᶜ) :=
  (ContinuousMap.id B).prodMap (normalFill i)

/-- The coordinate formula for the actual based inclusion, first on every chart loop. -/
theorem singleCoordinates_fillIn_chart_loop (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2)
    (γ : Path (b₀, ThricePuncturedSphere.basePt) (b₀, ThricePuncturedSphere.basePt)) :
    singleCoordinates τ hτ p q hpq b₀ i
      (FundamentalGroup.mapOfEq (fillIn τ p q i) (fillIn_basepoint τ hτ p q hpq b₀ i)
        (FundamentalGroup.fromPath (.mk (γ.map (pairChart τ hτ p q hpq).continuous)))) =
      fillCoordinates b₀ i (pairCoordinates τ hτ p q hpq b₀
        (FundamentalGroup.fromPath (.mk (γ.map (pairChart τ hτ p q hpq).continuous)))) := by
  rw [ContinuousMap.mapOfEq_fromPath_mk]
  have hpath : (((γ.map (pairChart τ hτ p q hpq).continuous).map
      (fillIn τ p q i).continuous).cast (fillIn_basepoint τ hτ p q hpq b₀ i).symm
      (fillIn_basepoint τ hτ p q hpq b₀ i).symm) =
      (γ.map (normalProductFill i).continuous).map (singleChart τ hτ p q hpq i).continuous := by
    ext t
    exact fillIn_pairChart τ hτ p q hpq i (γ t)
  rw [hpath, singleCoordinates_chart_loop, pairCoordinates_chart_loop]
  apply Prod.ext
  · congr 2
    ext t
    rfl
  · have h := DFunLike.congr_fun (normalFillCoordinates_eq i)
      (FundamentalGroup.fromPath (.mk (γ.map continuous_snd)))
    simpa only [normalFillCoordinates, MonoidHom.comp_apply, FundamentalGroup.map_fromPath,
      normalProductFill, fillCoordinates, MonoidHom.prodMap_apply] using h

/-- Both actual fill-in maps fix the core and project the free normal factor
onto the retained mark. -/
theorem singleCoordinates_fillIn (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2)
    (g : FundamentalGroup (tubeComplement τ {p, q}) (pairBasepoint τ hτ p q hpq b₀)) :
    singleCoordinates τ hτ p q hpq b₀ i
      (FundamentalGroup.mapOfEq (fillIn τ p q i) (fillIn_basepoint τ hτ p q hpq b₀ i) g) =
      fillCoordinates b₀ i (pairCoordinates τ hτ p q hpq b₀ g) := by
  obtain ⟨a, rfl⟩ := (FundamentalGroup.homeomorphMulEquiv
    (pairChart τ hτ p q hpq) (b₀, ThricePuncturedSphere.basePt)).surjective g
  obtain ⟨γ, rfl⟩ : ∃ γ : Path (b₀, ThricePuncturedSphere.basePt)
      (b₀, ThricePuncturedSphere.basePt), FundamentalGroup.fromPath (.mk γ) = a :=
    ⟨_, FundamentalGroup.fromPath_mk_out a⟩
  rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl,
    FundamentalGroup.map_fromPath]
  exact singleCoordinates_fillIn_chart_loop τ hτ p q hpq b₀ i γ

/-- Both actual inclusions evaluated on the first literal marked meridian. -/
theorem singleCoordinates_fillIn_meridian0 (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) :
    singleCoordinates τ hτ p q hpq b₀ i
      (FundamentalGroup.mapOfEq (fillIn τ p q i) (fillIn_basepoint τ hτ p q hpq b₀ i)
        (FundamentalGroup.fromPath (.mk (meridian0 τ hτ p q hpq b₀)))) =
      (1, if (0 : Fin 2) = i then Multiplicative.ofAdd 1 else 1) := by
  rw [singleCoordinates_fillIn, pairCoordinates_meridian0]
  simp [fillCoordinates]

/-- Both actual inclusions evaluated on the second literal marked meridian. -/
theorem singleCoordinates_fillIn_meridian1 (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) :
    singleCoordinates τ hτ p q hpq b₀ i
      (FundamentalGroup.mapOfEq (fillIn τ p q i) (fillIn_basepoint τ hτ p q hpq b₀ i)
        (FundamentalGroup.fromPath (.mk (meridian1 τ hτ p q hpq b₀)))) =
      (1, if (1 : Fin 2) = i then Multiplicative.ofAdd 1 else 1) := by
  rw [singleCoordinates_fillIn, pairCoordinates_meridian1]
  simp [fillCoordinates]

/-- Every core-direction loop is unchanged by either actual inclusion. -/
theorem singleCoordinates_fillIn_coreLoop (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) {b₀ : B} (i : Fin 2) (γ : Path b₀ b₀) :
    singleCoordinates τ hτ p q hpq b₀ i
      (FundamentalGroup.mapOfEq (fillIn τ p q i) (fillIn_basepoint τ hτ p q hpq b₀ i)
        (FundamentalGroup.fromPath (.mk (coreLoop τ hτ p q hpq γ)))) =
      (FundamentalGroup.fromPath (.mk γ), 1) := by
  rw [singleCoordinates_fillIn, pairCoordinates_coreLoop]
  simp [fillCoordinates]

/-- The image removed from the actual tube is exactly the union of the two actual slice images. -/
theorem image_normal_pair (τ : B × ℂ → X) (p q : ℂ) :
    τ '' (univ ×ˢ ({p, q} : Set ℂ)) =
      range (fun b => τ (b, p)) ∪ range (fun b => τ (b, q)) := by
  ext x
  constructor
  · rintro ⟨⟨b, z⟩, hz, rfl⟩
    rcases hz.2 with hz | hz
    · subst z
      exact Or.inl ⟨b, rfl⟩
    · rw [mem_singleton_iff] at hz
      subst z
      exact Or.inr ⟨b, rfl⟩
  · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨(b, p), ⟨mem_univ _, mem_insert _ _⟩, rfl⟩
    · exact ⟨(b, q), ⟨mem_univ _, mem_insert_of_mem _ rfl⟩, rfl⟩

/-- The first literal circle has the required geometric radius. -/
theorem norm_normalCircle0_sub (p q : ℂ) (t : unitInterval) :
    ‖p + (q - p) * (ThricePuncturedSphere.γ0 t : ℂ) - p‖ = ‖p - q‖ / 2 := by
  rw [add_sub_cancel_left, norm_mul, ThricePuncturedSphere.norm_coe_γ0, norm_sub_rev]
  ring

/-- The second literal circle has the same required geometric radius. -/
theorem norm_normalCircle1_sub (p q : ℂ) (t : unitInterval) :
    ‖p + (q - p) * (ThricePuncturedSphere.γ1 t : ℂ) - q‖ = ‖p - q‖ / 2 := by
  have h : p + (q - p) * (ThricePuncturedSphere.γ1 t : ℂ) - q =
      (q - p) * ((ThricePuncturedSphere.γ1 t : ℂ) - 1) := by
    ring
  rw [h, norm_mul, ThricePuncturedSphere.norm_coe_γ1_sub_one, norm_sub_rev]
  ring

/-- The actual meridian whose slice is being restored. -/
def erasedMeridian (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) :
    Path (pairBasepoint τ hτ p q hpq b₀) (pairBasepoint τ hτ p q hpq b₀) :=
  ((Path.refl b₀).prod (erasedLoop i)).map (pairChart τ hτ p q hpq).continuous

/-- The based disk contraction in the actual supplied tube, after filling the other slice. -/
def actualErasedContraction (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) :
    Path.Homotopy
      (((erasedMeridian τ hτ p q hpq b₀ i).map (fillIn τ p q i).continuous).cast
        (fillIn_basepoint τ hτ p q hpq b₀ i).symm
        (fillIn_basepoint τ hτ p q hpq b₀ i).symm)
      (Path.refl (singleBasepoint τ hτ p q hpq b₀ i)) :=
  ((Path.Homotopic.prodHomotopy (Path.Homotopy.refl (Path.refl b₀))
    (erasedContraction i)).map (singleChart τ hτ p q hpq i).toContinuousMap).cast
    (by ext t; exact (fillIn_pairChart τ hτ p q hpq i (b₀, erasedLoop i t)).symm)
    (by ext t; rfl)

/-- The actual contraction is the literal affine image of the straight-line disk contraction. -/
theorem coe_actualErasedContraction (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) (s t : unitInterval) :
    (actualErasedContraction τ hτ p q hpq b₀ i (s, t) : X) =
      τ (b₀, p + (q - p) * ((1 - (s : ℝ)) • (erasedLoop i t : ℂ) +
        (s : ℝ) • (ThricePuncturedSphere.basePt : ℂ))) := rfl

/-- The actual straight-line contraction remains in the geometric disk of radius `‖p-q‖/2`. -/
theorem actualErasedDisk_contraction_mem (p q : ℂ) (i : Fin 2)
    (s t : unitInterval) :
    p + (q - p) * ((1 - (s : ℝ)) • (erasedLoop i t : ℂ) +
      (s : ℝ) • (ThricePuncturedSphere.basePt : ℂ)) ∈
      closedBall (if i = 0 then q else p) (‖p - q‖ / 2) := by
  have h := erasedDisk_contraction_mem i s t
  rw [mem_closedBall, dist_eq_norm] at h ⊢
  have he (z : ℂ) : p + (q - p) * z - (if i = 0 then q else p) =
      (q - p) * (z - erasedPoint i) := by
    fin_cases i <;> simp only [erasedPoint, if_pos rfl, Fin.one_ne_zero, if_false] <;> ring
  rw [he, norm_mul]
  calc
    _ ≤ ‖q - p‖ * (1 / 2) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖p - q‖ / 2 := by rw [norm_sub_rev]; ring

/-- The actual disk used for either contraction misses the actual retained normal point. -/
theorem retainedPoint_not_actual_erased_disk (p q : ℂ) (hpq : p ≠ q) (i : Fin 2) :
    retainedPoint p q i ∉ closedBall (if i = 0 then q else p)
      (‖p - q‖ / 2) := by
  have hd : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  fin_cases i
  · simp only [retainedPoint, if_pos rfl, mem_closedBall, dist_eq_norm]
    linarith
  · simp only [retainedPoint, Fin.one_ne_zero, if_false, mem_closedBall, dist_eq_norm]
    rw [norm_sub_rev]
    linarith

/-- The restored meridian becomes null in the actual single-slice complement. -/
theorem fillIn_erasedMeridian (τ : B × ℂ → X) (hτ : Topology.IsEmbedding τ)
    (p q : ℂ) (hpq : p ≠ q) (b₀ : B) (i : Fin 2) :
    FundamentalGroup.mapOfEq (fillIn τ p q i) (fillIn_basepoint τ hτ p q hpq b₀ i)
      (FundamentalGroup.fromPath (.mk (erasedMeridian τ hτ p q hpq b₀ i))) = 1 := by
  rw [ContinuousMap.mapOfEq_fromPath_mk, FundamentalGroup.fromPath_mk_eq_one_iff]
  exact ⟨actualErasedContraction τ hτ p q hpq b₀ i⟩

end TauCeti.ParallelPairComplement
