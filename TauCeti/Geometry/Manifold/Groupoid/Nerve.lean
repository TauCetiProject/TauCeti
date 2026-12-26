/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Functor
public import TauCeti.Topology.CategoryTheory.ComposableArrows
import TauCeti.Geometry.Manifold.FiberProduct.Identity
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph

/-!
# The smooth nerve of a Lie groupoid

The strings of composable arrows of a Lie groupoid carry smooth atlases on the existing
topological nerve. In positive degree, splitting off the first arrow realizes the space as
the transverse fibre product of target with the first vertex of the tail. This is the smooth
counterpart of `CategoryTheory.ComposableArrows.precompHomeomorph`. In particular, dropping
the first vertex is a submersion even when the groupoid is not étale.

`contMDiffOn_nerve_iff` tests smoothness on all arrows. In positive degree,
`contMDiffOn_nerve_succ_iff` needs just the consecutive arrows. All simplicial operators
are smooth, and smoothness of a functor is equivalent to smoothness on the nerve levels.
The identifications in degrees zero, one and two recover objects, arrows and composable
pairs, with the middle face given by composition in traversal order.

The construction uses the transverse fibre-product charts as in
`TauCeti.exists_isManifold_iteratedFiberProduct_isSmoothEmbedding`, with different maps to
the object manifold at the two ends of each matching equation. No separation hypothesis on
the total arrow space is needed.
-/

public noncomputable section

open CategoryTheory CategoryTheory.ComposableArrows Module
open scoped Manifold ContDiff Simplicial

namespace TauCeti.IsLieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  (C : Type*) [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]

/-- Model for the space of `n` composable arrows. There are `n` arrows and, for positive
`n`, exactly `n - 1` matching equations over the object manifold. -/
abbrev nerveModel (E E' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (n : ℕ) :=
  𝓘(ℝ, Fin (n * finrank ℝ E' + finrank ℝ E - n * finrank ℝ E) → ℝ)

-- The induction needs the smoothness of the first vertex to form the next fibre product.
private structure Level (n d : ℕ) where
  charts : ChartedSpace (Fin d → ℝ) (ComposableArrows C n)
  manifold : letI := charts; IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (ComposableArrows C n)
  first : letI := charts; ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ (fun F : ComposableArrows C n ↦ F.left)

include J in
private theorem exists_zero (d : ℕ) (hd : d = finrank ℝ E + finrank ℝ E - finrank ℝ E) :
    ∃ L : Level I C 0 d, letI := L.charts
      ContMDiff I 𝓘(ℝ, Fin d → ℝ) ∞ (mk₀ : C → ComposableArrows C 0) := by
  subst d
  -- Use the identity base change to put degree zero in the same Euclidean models as
  -- the higher levels, even when the object charts take values in an arbitrary H.
  have hi : ContMDiff I I ∞ (id : C → C) := contMDiff_id
  let := transverseFiberProductChartedSpace (by simp) hi hi (fun p _ ↦ transverse_id_right id p)
  have := isManifold_transverseFiberProduct (by simp) hi hi (fun p _ ↦ transverse_id_right id p)
  let φ := transverseFiberProductIdRightDiffeomorph (by simp) hi
  let e := (zeroHomeomorph (contMDiff_source I J C).continuous
    (contMDiff_unit (I := I) (J := J)).continuous).trans φ.symm.toHomeomorph
  let K := 𝓘(ℝ, Fin (finrank ℝ E + finrank ℝ E - finrank ℝ E) → ℝ)
  let := e.pullbackChartedSpace (H := Fin (finrank ℝ E + finrank ℝ E - finrank ℝ E) → ℝ)
  have := e.pullback_isManifold K ∞
  let ψ := (e.pullbackDiffeomorph K ∞).trans φ
  have hψ (F : ComposableArrows C 0) : ψ F = F.obj 0 := by
    dsimp only [ψ]
    rw [Diffeomorph.coe_trans, Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph]
    simp only [e, Homeomorph.trans_apply, Diffeomorph.coe_toHomeomorph,
      Diffeomorph.apply_symm_apply, zeroHomeomorph_apply]
  refine ⟨⟨inferInstance, inferInstance, ψ.contMDiff.congr fun F ↦ (hψ F).symm⟩, ?_⟩
  exact ψ.symm.contMDiff.congr fun x ↦ ψ.injective <|
    (hψ (mk₀ x)).trans (ψ.apply_symm_apply x).symm

include J in
private theorem exists_succ {n d : ℕ} (L : Level I C n d) (d' : ℕ)
    (hd : d' = finrank ℝ E' + finrank ℝ (Fin d → ℝ) - finrank ℝ E) :
    ∃ L' : Level I C (n + 1) d', letI := L.charts; letI := L'.charts
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d' → ℝ) (J.prod 𝓘(ℝ, Fin d → ℝ)) ∞
        (fun F : ComposableArrows C (n + 1) ↦ (F.totalArrow 0 1 (Fin.zero_le _), F.δ₀)) ∧
      Manifold.IsSubmersion 𝓘(ℝ, Fin d' → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞
        (fun F : ComposableArrows C (n + 1) ↦ F.δ₀) := by
  subst d'
  let := L.charts
  have := L.manifold
  have ht := isSubmersion_target I J C
  have htr := fun (p : Quiver.Total C × ComposableArrows C n) (_ : p.1.right = p.2.left) ↦
    transverse_of_isSubmersion_left (IY := 𝓘(ℝ, Fin d → ℝ)) (g := fun F ↦ F.left) (by simp) ht p
  let := transverseFiberProductChartedSpace (by simp) ht.contMDiff L.first htr
  have := isManifold_transverseFiberProduct (by simp) ht.contMDiff L.first htr
  have he := isSmoothEmbedding_coe_transverseFiberProduct (by simp) ht.contMDiff L.first htr
  have hs := isSubmersion_snd_transverseFiberProduct (by simp) ht.contMDiff L.first htr ht
  have htop := isTopologicalGroupoid I J C
  let e := precompHomeomorph htop.continuous_source htop.continuous_unit
    (by simpa only [Quiver.Total.comp_def] using htop.continuous_comp) n
  let D := finrank ℝ E' + finrank ℝ (Fin d → ℝ) - finrank ℝ E
  let := e.pullbackChartedSpace (H := Fin D → ℝ)
  have := e.pullback_isManifold 𝓘(ℝ, Fin D → ℝ) ∞
  let φ := e.pullbackDiffeomorph 𝓘(ℝ, Fin D → ℝ) ∞
  have he' := isSmoothEmbedding_comp_diffeomorph φ he
  have hs' := φ.isLocalDiffeomorph.isSubmersion_comp hs
  simp only [φ, Homeomorph.coe_pullbackDiffeomorph, Function.comp_def, e,
    precompHomeomorph_apply] at he' hs'
  refine ⟨⟨inferInstance, inferInstance, ?_⟩, he', hs'⟩
  exact ((contMDiff_source I J C).comp he'.contMDiff.fst).congr fun F ↦
    (totalArrow_left F 0 1 (Fin.zero_le _)).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem dim_succ (n : ℕ) :
    (n + 1) * finrank ℝ E' + finrank ℝ E - (n + 1) * finrank ℝ E =
      finrank ℝ E' + finrank ℝ (Fin (n * finrank ℝ E' + finrank ℝ E - n * finrank ℝ E) → ℝ) -
        finrank ℝ E := by
  rw [finrank_fin_fun, Nat.succ_mul, Nat.succ_mul]
  rcases le_total (finrank ℝ E) (finrank ℝ E') with h | h
  · have := Nat.mul_le_mul_left n h
    omega
  · omega

private def level (n : ℕ) : Level I C n
    (n * finrank ℝ E' + finrank ℝ E - n * finrank ℝ E) :=
  match n with
  | 0 => (exists_zero I J C _ (by simp)).choose
  | m + 1 => (exists_succ I J C (level m) _ (dim_succ m)).choose

/-- Atlas on the space of composable strings, obtained by successively adjoining one
arrow to the front of the string. Use locally with `letI := nerveChartedSpace I J C n`. -/
@[instance_reducible]
def nerveChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n * finrank ℝ E' + finrank ℝ E - n * finrank ℝ E) → ℝ)
      (ComposableArrows C n) :=
  (level I J C n).charts

/-- Each level of the topological nerve is a smooth manifold. -/
theorem isManifold_nerve (n : ℕ) :
    letI := nerveChartedSpace I J C n
    IsManifold (nerveModel E E' n) ∞ (ComposableArrows C n) :=
  (level I J C n).manifold

/-- The initial vertex of a composable string depends smoothly on the string. -/
private theorem contMDiff_left (n : ℕ) :
    letI := nerveChartedSpace I J C n
    ContMDiff (nerveModel E E' n) I ∞ (fun F : ComposableArrows C n ↦ F.left) :=
  (level I J C n).first

/-- A vertex viewed as a string of length zero depends smoothly on the vertex. -/
private theorem contMDiff_mk₀ :
    letI := nerveChartedSpace I J C 0
    ContMDiff I (nerveModel E E' 0) ∞ (mk₀ : C → ComposableArrows C 0) := by
  unfold nerveChartedSpace
  rw [level]
  exact (exists_zero I J C _ (by simp)).choose_spec

/-- Splitting off the first arrow embeds the strings smoothly in the product of the
arrow space and the space of tails. Its image is cut out by the matching endpoint equation. -/
theorem isSmoothEmbedding_first_tail (n : ℕ) :
    letI := nerveChartedSpace I J C n
    letI := nerveChartedSpace I J C (n + 1)
    Manifold.IsSmoothEmbedding (nerveModel E E' (n + 1)) (J.prod (nerveModel E E' n)) ∞
      (fun F : ComposableArrows C (n + 1) ↦ (F.totalArrow 0 1 (Fin.zero_le _), F.δ₀)) := by
  unfold nerveChartedSpace
  rw [level.eq_2]
  exact (exists_succ I J C (level I J C n) _ (dim_succ n)).choose_spec.1

/-- The first face of the smooth nerve is a submersion. -/
theorem isSubmersion_δ₀ (n : ℕ) :
    letI := nerveChartedSpace I J C n
    letI := nerveChartedSpace I J C (n + 1)
    Manifold.IsSubmersion (nerveModel E E' (n + 1)) (nerveModel E E' n) ∞
      (fun F : ComposableArrows C (n + 1) ↦ F.δ₀) := by
  unfold nerveChartedSpace
  rw [level.eq_2]
  exact (exists_succ I J C (level I J C n) _ (dim_succ n)).choose_spec.2

section UniversalProperty

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace W] {K : ModelWithCorners ℝ V W}
  [TopologicalSpace X] [ChartedSpace W X] {s : Set X} {r : ℕ∞ω}

/-- A family of nonempty strings is smooth on a set exactly when its first arrow and
its tail are smooth there, at any differentiability order up to `∞`. -/
theorem contMDiffOn_iff_first_tail (hr : r ≤ ∞) {n : ℕ}
    {f : X → ComposableArrows C (n + 1)} :
    letI := nerveChartedSpace I J C n
    letI := nerveChartedSpace I J C (n + 1)
    ContMDiffOn K (nerveModel E E' (n + 1)) r f s ↔
      ContMDiffOn K J r (fun x ↦ (f x).totalArrow 0 1 (Fin.zero_le _)) s ∧
      ContMDiffOn K (nerveModel E E' n) r (fun x ↦ (f x).δ₀) s := by
  let := nerveChartedSpace I J C n
  let := nerveChartedSpace I J C (n + 1)
  have := isManifold_nerve I J C n
  have := isManifold_nerve I J C (n + 1)
  rw [((isSmoothEmbedding_first_tail I J C n).of_le hr).contMDiffOn_iff_comp,
    contMDiffOn_prod_iff]
  rfl

/-- A family of strings is `C^r` on a set iff each of its arrows, including identity arrows,
is `C^r` there. Including the identities makes the criterion work in degree zero. -/
theorem contMDiffOn_nerve_iff (hr : r ≤ ∞) {n : ℕ} {f : X → ComposableArrows C n} :
    letI := nerveChartedSpace I J C n
    ContMDiffOn K (nerveModel E E' n) r f s ↔
      ∀ i j (hij : i ≤ j), ContMDiffOn K J r (fun x ↦ (f x).totalArrow i j hij) s := by
  induction n with
  | zero =>
    let := nerveChartedSpace I J C 0
    constructor
    · intro hf i j hij
      obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      simp only [totalArrow_self]
      exact ((contMDiff_unit (I := I) (J := J) (C := C)).of_le hr).comp_contMDiffOn
        (((contMDiff_left I J C 0).of_le hr).comp_contMDiffOn hf)
    · intro h
      have hl := ((contMDiff_source I J C).of_le hr).comp_contMDiffOn (h 0 0 le_rfl)
      simp only [Function.comp_def, totalArrow_left] at hl
      exact (((contMDiff_mk₀ I J C).of_le hr).comp_contMDiffOn hl).congr fun _ _ ↦ ext₀ rfl
  | succ n ih =>
    let := nerveChartedSpace I J C n
    let := nerveChartedSpace I J C (n + 1)
    rw [contMDiffOn_iff_first_tail I J C hr, ih]
    -- The tail is reindexing along successor.
    have tail (i j : Fin (n + 1)) (h : i ≤ j) (x : X) :
        (f x).δ₀.totalArrow i j h =
          (f x).totalArrow i.succ j.succ (Fin.succ_le_succ_iff.mpr h) :=
      (f x).totalArrow_whiskerLeft (Fin.succFunctor (n + 1)) i j h
    simp only [tail]
    refine ⟨fun ⟨ha, ht⟩ i j hij ↦ ?_, fun h ↦ ⟨h _ _ _, fun _ _ _ ↦ h _ _ _⟩⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp only [totalArrow_self]
      have hl := ((contMDiff_source I J C).of_le hr).comp_contMDiffOn ha
      simp only [Function.comp_def, totalArrow_left] at hl
      exact ((contMDiff_unit (I := I) (J := J) (C := C)).of_le hr).comp_contMDiffOn hl
    · rename_i j
      -- The arrow from vertex zero is the first edge followed by an arrow of the tail.
      exact (ha.totalComp I J C hr (ht 0 j (Fin.zero_le _)) (fun x ↦ by
        simp only [totalArrow_right, totalArrow_left, Fin.succ_zero_eq_one])).congr fun x _ ↦ by
          simp only [Quiver.Total.comp_def, totalArrow_def, Fin.succ_zero_eq_one,
            eqToHom_refl, Category.id_comp, ← Functor.map_comp, homOfLE_comp]
    · exact (Fin.succ_ne_zero _ (le_antisymm hij (Fin.zero_le _))).elim
    · exact ht _ _ (Fin.succ_le_succ_iff.mp hij)

/-- A map to a nerve level is smooth exactly when every total arrow is smooth. -/
theorem contMDiff_nerve_iff (hr : r ≤ ∞) {n : ℕ} {f : X → ComposableArrows C n} :
    letI := nerveChartedSpace I J C n
    ContMDiff K (nerveModel E E' n) r f ↔
      ∀ i j (hij : i ≤ j), ContMDiff K J r (fun x ↦ (f x).totalArrow i j hij) := by
  let := nerveChartedSpace I J C n
  simp only [← contMDiffOn_univ, contMDiffOn_nerve_iff I J C hr]

/-- In positive degree it suffices to test the consecutive arrows. Neither the vertices
nor the nonconsecutive composites impose further smoothness conditions. -/
theorem contMDiffOn_nerve_succ_iff (hr : r ≤ ∞) {n : ℕ}
    {f : X → ComposableArrows C (n + 1)} :
    letI := nerveChartedSpace I J C (n + 1)
    ContMDiffOn K (nerveModel E E' (n + 1)) r f s ↔
      ∀ i : Fin (n + 1),
        ContMDiffOn K J r (fun x ↦ (f x).totalArrow i.castSucc i.succ i.castSucc_le_succ) s := by
  refine ⟨fun hf i ↦ (contMDiffOn_nerve_iff I J C hr).1 hf _ _ _, ?_⟩
  induction n with
  | zero =>
    intro h
    let := nerveChartedSpace I J C 0
    let := nerveChartedSpace I J C 1
    rw [contMDiffOn_iff_first_tail I J C hr]
    refine ⟨h 0, ?_⟩
    have ht := ((contMDiff_target I J C).of_le hr).comp_contMDiffOn (h 0)
    simp only [Function.comp_def, totalArrow_right] at ht
    exact (((contMDiff_mk₀ I J C).of_le hr).comp_contMDiffOn ht).congr fun x _ ↦
      ext₀ (δ₀_left (f x))
  | succ n ih =>
    intro h
    let := nerveChartedSpace I J C (n + 1)
    let := nerveChartedSpace I J C (n + 2)
    rw [contMDiffOn_iff_first_tail I J C hr]
    refine ⟨h 0, ih fun i ↦ (h i.succ).congr fun x _ ↦ ?_⟩
    exact (f x).totalArrow_whiskerLeft (Fin.succFunctor (n + 2)) _ _ _

/-- A family of positive-length strings is `C^r` iff its consecutive arrows are `C^r`. -/
theorem contMDiff_nerve_succ_iff (hr : r ≤ ∞) {n : ℕ}
    {f : X → ComposableArrows C (n + 1)} :
    letI := nerveChartedSpace I J C (n + 1)
    ContMDiff K (nerveModel E E' (n + 1)) r f ↔
      ∀ i : Fin (n + 1),
        ContMDiff K J r (fun x ↦ (f x).totalArrow i.castSucc i.succ i.castSucc_le_succ) := by
  let := nerveChartedSpace I J C (n + 1)
  simp only [← contMDiffOn_univ, contMDiffOn_nerve_succ_iff I J C hr]

end UniversalProperty

/-- Reading any arrow of a string is smooth, including composites and identities. -/
theorem contMDiff_totalArrow {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    letI := nerveChartedSpace I J C n
    ContMDiff (nerveModel E E' n) J ∞ (fun F : ComposableArrows C n ↦ F.totalArrow i j hij) := by
  let := nerveChartedSpace I J C n
  exact (contMDiff_nerve_iff I J C le_rfl).1 contMDiff_id i j hij

/-- Reading any vertex of a string is smooth. -/
theorem contMDiff_obj {n : ℕ} (i : Fin (n + 1)) :
    letI := nerveChartedSpace I J C n
    ContMDiff (nerveModel E E' n) I ∞ (fun F : ComposableArrows C n ↦ F.obj i) := by
  let := nerveChartedSpace I J C n
  simpa only [Function.comp_def, totalArrow_left] using
    (contMDiff_source I J C).comp (contMDiff_totalArrow I J C i i le_rfl)

/-- Every simplicial operator on the nerve of a Lie groupoid is smooth. -/
theorem contMDiff_nerve_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    letI := nerveChartedSpace I J C n
    letI := nerveChartedSpace I J C m
    ContMDiff (M' := ComposableArrows C m) (nerveModel E E' n) (nerveModel E E' m) ∞
      (fun F : ComposableArrows C n ↦ ((nerve C).map θ.op F : ComposableArrows C m)) := by
  let := nerveChartedSpace I J C n
  let := nerveChartedSpace I J C m
  exact (contMDiff_nerve_iff I J C le_rfl).2 fun i j hij ↦ by
    simp only [nerve.totalArrow_map]
    exact contMDiff_totalArrow I J C _ _ _

/-- All face maps of the nerve are smooth. -/
theorem contMDiff_nerve_δ {n : ℕ} (i : Fin (n + 2)) :
    letI := nerveChartedSpace I J C (n + 1)
    letI := nerveChartedSpace I J C n
    ContMDiff (M' := ComposableArrows C n) (nerveModel E E' (n + 1)) (nerveModel E E' n) ∞
      (fun F : ComposableArrows C (n + 1) ↦ ((nerve C).δ i F : ComposableArrows C n)) :=
  contMDiff_nerve_map I J C (SimplexCategory.δ i)

/-- All degeneracy maps of the nerve are smooth. -/
theorem contMDiff_nerve_σ {n : ℕ} (i : Fin (n + 1)) :
    letI := nerveChartedSpace I J C n
    letI := nerveChartedSpace I J C (n + 1)
    ContMDiff (M' := ComposableArrows C (n + 1)) (nerveModel E E' n) (nerveModel E E' (n + 1)) ∞
      (fun F : ComposableArrows C n ↦ ((nerve C).σ i F : ComposableArrows C (n + 1))) :=
  contMDiff_nerve_map I J C (SimplexCategory.σ i)

/-- Inserting an identity at any vertex is a smooth embedding. -/
theorem isSmoothEmbedding_nerve_σ {n : ℕ} (i : Fin (n + 1)) :
    letI := nerveChartedSpace I J C n
    letI := nerveChartedSpace I J C (n + 1)
    Manifold.IsSmoothEmbedding (N := ComposableArrows C (n + 1))
      (nerveModel E E' n) (nerveModel E E' (n + 1)) ∞
      (fun F : ComposableArrows C n ↦ ((nerve C).σ i F : ComposableArrows C (n + 1))) := by
  let := nerveChartedSpace I J C n
  let := nerveChartedSpace I J C (n + 1)
  have := isManifold_nerve I J C n
  have := isManifold_nerve I J C (n + 1)
  exact (contMDiff_nerve_σ I J C i).isSmoothEmbedding_of_leftInverse (by simp)
    ((contMDiff_nerve_δ I J C i.castSucc).of_le (by simp)) ((nerve C).δ_comp_σ_self_apply i)

/-! ### Agreement with the structure maps in low degrees -/

/-- The zero-simplices form the original object manifold. -/
def nerveZeroDiffeomorph :
    letI := nerveChartedSpace I J C 0
    ComposableArrows C 0 ≃ₘ^∞⟮nerveModel E E' 0, I⟯ C := by
  let := nerveChartedSpace I J C 0
  let e := zeroHomeomorph (contMDiff_source I J C).continuous
    (contMDiff_unit (I := I) (J := J)).continuous
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := (contMDiff_left I J C 0).congr fun F ↦ zeroHomeomorph_apply _ _ F
      contMDiff_invFun := (contMDiff_mk₀ I J C).congr fun x ↦ zeroHomeomorph_symm_apply _ _ x }

@[simp]
theorem nerveZeroDiffeomorph_apply (F : ComposableArrows C 0) :
    nerveZeroDiffeomorph I J C F = F.obj 0 :=
  zeroHomeomorph_apply (contMDiff_source I J C).continuous
    (contMDiff_unit (I := I) (J := J)).continuous F

@[simp]
theorem nerveZeroDiffeomorph_symm_apply (x : C) :
    letI := nerveChartedSpace I J C 0
    (nerveZeroDiffeomorph I J C).symm x = mk₀ x :=
  zeroHomeomorph_symm_apply (contMDiff_source I J C).continuous
    (contMDiff_unit (I := I) (J := J)).continuous x

/-- The one-simplices form the original arrow manifold. -/
def nerveOneDiffeomorph :
    letI := nerveChartedSpace I J C 1
    ComposableArrows C 1 ≃ₘ^∞⟮nerveModel E E' 1, J⟯ Quiver.Total C := by
  let := nerveChartedSpace I J C 1
  refine
    { toFun F := F.totalArrow 0 1 (Fin.zero_le _)
      invFun a := mk₁ a.hom
      left_inv := fun F ↦ by
        dsimp only
        rw [totalArrow_def]
        exact mk₁_hom F
      right_inv := fun a ↦ by simp only [totalArrow_def]; rfl
      contMDiff_toFun := contMDiff_totalArrow I J C 0 1 _
      contMDiff_invFun := (contMDiff_nerve_succ_iff I J C le_rfl).2 fun i ↦ ?_ }
  obtain rfl := Fin.eq_zero i
  simp only [totalArrow_def]
  exact contMDiff_id

@[simp]
theorem nerveOneDiffeomorph_apply (F : ComposableArrows C 1) :
    nerveOneDiffeomorph I J C F = F.totalArrow 0 1 (Fin.zero_le _) := (rfl)

@[simp]
theorem nerveOneDiffeomorph_symm_apply (a : Quiver.Total C) :
    letI := nerveChartedSpace I J C 1
    (nerveOneDiffeomorph I J C).symm a = mk₁ a.hom := (rfl)

/-- The two-simplices form the original transverse fibre product of target and source,
with the two arrows in traversal order. -/
def nerveTwoDiffeomorph :
    letI := nerveChartedSpace I J C 2
    letI := composablePairsChartedSpace I J C
    ComposableArrows C 2 ≃ₘ^∞⟮nerveModel E E' 2,
      𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ)⟯
      {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} := by
  let := nerveChartedSpace I J C 2
  let := composablePairsChartedSpace I J C
  have := isManifold_composablePairs I J C
  let join := fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
    mk₂ (p.val.1.hom ≫ eqToHom p.property) p.val.2.hom
  have h₀ (p) : (join p).totalArrow 0 1 (by decide) = p.val.1 :=
    totalArrow_precomp_zero_one p.val.1 (mk₁ p.val.2.hom) p.property
  have h₁ (p) : (join p).totalArrow 1 2 (by decide) = p.val.2 := by
    rw [totalArrow_def]
    rfl
  refine
    { toFun F := ⟨(F.totalArrow 0 1 (by decide), F.totalArrow 1 2 (by decide)), by simp⟩
      invFun := join
      left_inv := ?_
      right_inv := fun p ↦ Subtype.ext (Prod.ext (h₀ p) (h₁ p))
      contMDiff_toFun := (contMDiff_composablePairs_iff I J C le_rfl).2
        ⟨contMDiff_totalArrow I J C _ _ _, contMDiff_totalArrow I J C _ _ _⟩
      contMDiff_invFun := (contMDiff_nerve_succ_iff I J C le_rfl).2 fun i ↦ ?_ }
  · intro F
    refine ext_succ_of_totalArrow ?_ (h₀ _)
    dsimp only [join, mk₂]
    rw [precomp_δ₀, totalArrow_def]
    exact mk₁_hom F.δ₀
  · have h := (isSmoothEmbedding_coe_composablePairs I J C).contMDiff
    fin_cases i
    · exact h.fst.congr h₀
    · exact h.snd.congr h₁

@[simp]
theorem nerveTwoDiffeomorph_apply (F : ComposableArrows C 2) :
    (nerveTwoDiffeomorph I J C F).val =
      (F.totalArrow 0 1 (by decide), F.totalArrow 1 2 (by decide)) := (rfl)

@[simp]
theorem nerveTwoDiffeomorph_symm_apply
    (p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left}) :
    letI := nerveChartedSpace I J C 2
    letI := composablePairsChartedSpace I J C
    (nerveTwoDiffeomorph I J C).symm p = mk₂ (p.val.1.hom ≫ eqToHom p.property) p.val.2.hom :=
  (rfl)

/-- Under the low-degree identifications the middle face is groupoid multiplication. -/
theorem nerveOneDiffeomorph_δ_one
    (p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left}) :
    letI := nerveChartedSpace I J C 2
    letI := composablePairsChartedSpace I J C
    nerveOneDiffeomorph I J C ((nerve C).δ (1 : Fin 3) ((nerveTwoDiffeomorph I J C).symm p)) =
      p.val.1.comp p.val.2 p.property := by
  let := nerveChartedSpace I J C 2
  let := composablePairsChartedSpace I J C
  rw [nerveTwoDiffeomorph_symm_apply, nerve.δ₁_mk₂_eq, nerveOneDiffeomorph_apply,
    totalArrow_def, Quiver.Total.comp_def]
  exact congrArg (fun f ↦ (⟨p.val.1.left, p.val.2.right, f⟩ : Quiver.Total C))
    (Category.assoc _ _ _)

/-! ### Functoriality -/

variable {V W V' W' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace W]
  (I' : ModelWithCorners ℝ V W) [I'.Boundaryless]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [TopologicalSpace W']
  (J' : ModelWithCorners ℝ V' W') [J'.Boundaryless]
  {D : Type*} [Category D] [IsGroupoid D]
  [TopologicalSpace D] [ChartedSpace W D] [IsManifold I' ∞ D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace W' (Quiver.Total D)]
  [IsManifold J' ∞ (Quiver.Total D)] [IsLieGroupoid I' J' D]

/-- A functor is `C^r` exactly when it induces `C^r` maps at every level of the nerve. -/
theorem _root_.CategoryTheory.Functor.isContMDiff_iff_contMDiff_mapComposableArrows
    {r : ℕ∞ω} (hr : r ≤ ∞) (Φ : C ⥤ D) :
    Φ.IsContMDiff I I' J J' r ↔ ∀ n : ℕ,
      letI := nerveChartedSpace I J C n
      letI := nerveChartedSpace I' J' D n
      ContMDiff (nerveModel E E' n) (nerveModel V V' n) r (Φ.mapComposableArrows n).obj := by
  rw [Functor.isContMDiff_iff_contMDiff_mapTotal hr]
  constructor
  · intro h n
    let := nerveChartedSpace I J C n
    let := nerveChartedSpace I' J' D n
    exact (contMDiff_nerve_iff I' J' D hr).2 fun i j hij ↦ by
      simpa only [totalArrow_mapComposableArrows_obj, Function.comp_def] using
        h.comp ((contMDiff_totalArrow I J C i j hij).of_le hr)
  · intro h
    let := nerveChartedSpace I J C 1
    let := nerveChartedSpace I' J' D 1
    have ha := (contMDiff_nerve_iff I' J' D hr).1 (h 1) 0 1 (Fin.zero_le _)
    let e := nerveOneDiffeomorph I J C
    exact (ha.comp (e.symm.contMDiff.of_le hr)).congr fun a ↦ by
      rw [Function.comp_apply, totalArrow_mapComposableArrows_obj,
        ← nerveOneDiffeomorph_apply I J C, e.apply_symm_apply]

end TauCeti.IsLieGroupoid
