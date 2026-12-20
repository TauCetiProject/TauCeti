/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Stokes.Sheaf
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Summation
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
import TauCeti.Analysis.Complex.Cardinality
import TauCeti.Analysis.Meromorphic.DifferenceEquation.Admissible.Choice

/-! # Stokes torsors and pointed cohomology classes

For a unit `q : ℂˣ`, an ordered slope labelling `μ : m → α`, and matrix systems `A, B` on `ℂˣ`,
`StokesGaugeSection μ A B U` consists of holomorphic block upper-unitriangular matrices `G` on
`stokesDomain U` satisfying `G (q * z) * A z = B z * G z`, extended by `1` outside. They form a
sheaf `stokesGaugeSheaf q μ A B` with a simply transitive left action of `stokesSheaf q μ B` on
every open; when locally nonempty, they define a torsor `stokesTorsorOfLocallyNonempty` whose
morphisms correspond bijectively to global gauges on `ℂˣ`.

For contracting `q` (`‖(q : ℂ)‖ < 1`), integral slopes `μ : m → ℤ`, and `C ∈ leviSubgroup μ ℂ`,
meromorphic summation along admissible directions supplies local sections for every holomorphic
block upper-triangular system `A` with graded diagonal `scaleRowsBySlopeEval μ C.val`, giving a
torsor `stokesTorsor` and class `stokesClass` in `CategoryTheory.Sheaf.NonabelianH1` whose
cocycle on overlaps matches `StokesSection.transition`.

Positive-gap inhomogeneous Laurent rigidity shows that the single-block equation
`X (q * z) * B - z ^ d • (A * X z) = ∑ k : Fin d, z ^ k • y k` forces `X = 0` and `y = 0`
when `‖(q : ℂ)‖ < 1`, `d > 0`, `A, B` are invertible, and `X` is holomorphic on `ℂˣ`.
By induction on the slope gap, a global gauge
between two Birkhoff–Guenther normal forms forces equality of coordinates and equals `1` on `ℂˣ`,
so `birkhoffGuentherStokesClass` is injective and maps `0` to `1`.

## References

* J.-P. Ramis, J. Sauloy, C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §4.4 and Theorem 4.4.1.
* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, Ann. Fac. Sci. Toulouse **33** (2024), 647–679, after Cor. 3.4 and Thm. 3.5.
  https://doi.org/10.5802/afst.1784
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology Matrix Filter Set Metric
open TauCeti.BlockTriangularGroup
open TopologicalSpace.Opens (stokesDomain isOpen_stokesDomain)

universe u

namespace TauCeti

/-! ### Local holomorphic block-unitriangular gauges -/

section GaugeSections

variable {m : Type u} [Fintype m] [DecidableEq m] {q : ℂˣ} {α : Type*} [LinearOrder α]

/-- A holomorphic block upper-unitriangular gauge intertwining `A` and `B` on the lift of an open
of the multiplicative elliptic curve, extended by the identity outside the lift. -/
structure StokesGaugeSection (μ : m → α) (A B : ℂ → Matrix m m ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) where
  /-- Matrix on the punctured plane, extended by the identity. -/
  val : ℂ → Matrix m m ℂ
  /-- Normalization to the identity outside the lifted open. -/
  outside : ∀ z ∉ stokesDomain U, val z = 1
  /-- The matrix acts trivially on the associated graded. -/
  triangular : ∀ z ∈ stokesDomain U, (val z).BlockUnitriangular μ
  /-- Entrywise holomorphicity on the lifted open. -/
  analytic : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ val z i j) (stokesDomain U)
  /-- Intertwining equation `val (q * z) * A z = B z * val z`. -/
  horizontal : ∀ z ∈ stokesDomain U, val ((q : ℂ) * z) * A z = B z * val z

attribute [simp] StokesGaugeSection.outside

namespace StokesGaugeSection

variable {μ : m → α} {A A₁ A₂ A₃ B : ℂ → Matrix m m ℂ}
variable {U V W : Opens (ℂˣ ⧸ Subgroup.zpowers q)} {z : ℂ}

@[ext] theorem ext {G₁ G₂ : StokesGaugeSection μ A B U}
    (h : ∀ z ∈ stokesDomain U, G₁.val z = G₂.val z) : G₁ = G₂ := by
  have he := Set.EqOn.eq_of_one_off h G₁.outside G₂.outside; cases G₁; cases G₂; congr

/-- Extend a local holomorphic block upper-unitriangular intertwiner by `1` off the lifted open. -/
def ofLocal (G : ℂ → Matrix m m ℂ) (ht : ∀ z ∈ stokesDomain U, (G z).BlockUnitriangular μ)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ G z i j) (stokesDomain U))
    (hh : ∀ z ∈ stokesDomain U, G ((q : ℂ) * z) * A z = B z * G z) : StokesGaugeSection μ A B U :=
  ⟨(stokesDomain U).mulIndicator G, fun _ hz ↦ Set.mulIndicator_of_notMem hz _,
    fun _ hz ↦ by rw [Set.mulIndicator_of_mem hz]; exact ht _ hz,
    fun i j ↦ (ha i j).congr (isOpen_stokesDomain U) fun _ hz ↦ by rw [Set.mulIndicator_of_mem hz],
    fun _ hz ↦ by
      rw [Set.mulIndicator_of_mem hz, Set.mulIndicator_of_mem (mul_mem_stokesDomain hz), hh _ hz]⟩
@[simp] theorem val_ofLocal (G : ℂ → Matrix m m ℂ) (ht ha hh) (hz : z ∈ stokesDomain U) :
    (ofLocal (μ := μ) (A := A) (B := B) (U := U) G ht ha hh).val z = G z :=
  Set.mulIndicator_of_mem hz _
/-- Restrict a local gauge section to a smaller open of the quotient. -/
def restrict (h : V ≤ U) (G : StokesGaugeSection μ A B U) : StokesGaugeSection μ A B V :=
  ofLocal G.val (fun _ hz ↦ G.triangular _ (stokesDomain_mono h hz))
    (fun i j ↦ (G.analytic i j).mono (stokesDomain_mono h))
    (fun _ hz ↦ G.horizontal _ (stokesDomain_mono h hz))
@[simp] theorem val_restrict (h : V ≤ U) (G : StokesGaugeSection μ A B U)
    (hz : z ∈ stokesDomain V) : (G.restrict h).val z = G.val z := val_ofLocal _ _ _ _ hz
@[simp] theorem restrict_rfl (G : StokesGaugeSection μ A B U) : G.restrict le_rfl = G :=
  ext fun _ hz ↦ val_restrict le_rfl G hz
@[simp] theorem restrict_restrict (h : V ≤ U) (h' : W ≤ V) (G : StokesGaugeSection μ A B U) :
    (G.restrict h).restrict h' = G.restrict (h'.trans h) := ext fun _ hz ↦ by
  rw [val_restrict h' _ hz, val_restrict h _ (stokesDomain_mono h' hz),
    val_restrict (h'.trans h) _ hz]
/-- The identity gauge section from a system to itself. -/
def id (A : ℂ → Matrix m m ℂ) (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) : StokesGaugeSection μ A A U :=
  ⟨fun _ ↦ 1, fun _ _ ↦ rfl, fun _ _ ↦ Matrix.blockUnitriangular_one,
    fun _ _ _ _ ↦ analyticAt_const, fun _ _ ↦ by simp⟩
@[simp] theorem val_id (A : ℂ → Matrix m m ℂ) (z : ℂ) :
    (id (μ := μ) A U).val z = 1 := (rfl)

@[simp] theorem restrict_id (h : V ≤ U) :
    (id (μ := μ) A U).restrict h = id A V :=
  ext fun _ hz ↦ by rw [val_restrict h _ hz, val_id, val_id]

/-- Composition of local gauge sections, given by pointwise matrix multiplication. -/
def comp (G : StokesGaugeSection μ A₂ A₃ U) (H : StokesGaugeSection μ A₁ A₂ U) :
    StokesGaugeSection μ A₁ A₃ U :=
  ⟨fun z ↦ G.val z * H.val z, fun z hz ↦ by rw [G.outside z hz, H.outside z hz, one_mul],
    fun z hz ↦ (G.triangular z hz).mul (H.triangular z hz),
    fun i j z hz ↦ AnalyticAt.matrix_mul_apply (fun a b ↦ G.analytic a b z hz)
      (fun a b ↦ H.analytic a b z hz) i j,
    fun z hz ↦ by
      rw [Matrix.mul_assoc, H.horizontal z hz, ← Matrix.mul_assoc,
        G.horizontal z hz, Matrix.mul_assoc]⟩
@[simp] theorem val_comp (G : StokesGaugeSection μ A₂ A₃ U) (H : StokesGaugeSection μ A₁ A₂ U)
    (z : ℂ) : (G.comp H).val z = G.val z * H.val z := (rfl)
@[simp] theorem restrict_comp (h : V ≤ U) (G : StokesGaugeSection μ A₂ A₃ U)
    (H : StokesGaugeSection μ A₁ A₂ U) :
    (G.comp H).restrict h = (G.restrict h).comp (H.restrict h) :=
  ext fun _ hz ↦ by simp only [val_restrict h _ hz, val_comp]

/-- Inverse of a local gauge section, given by pointwise matrix inversion. -/
def inv (G : StokesGaugeSection μ A B U) : StokesGaugeSection μ B A U :=
  ⟨fun z ↦ (G.val z)⁻¹, fun z hz ↦ by simp [G.outside z hz],
    fun z hz ↦ (G.triangular z hz).inv,
    fun i j z hz ↦ AnalyticAt.matrix_inv_apply (fun a b ↦ G.analytic a b z hz)
      (G.triangular z hz).isUnit_det.ne_zero i j,
    fun z hz ↦ by
      simpa only [mul_one] using Matrix.nonsing_inv_mul_mul_eq_mul_nonsing_inv_mul
        (G.horizontal z hz) (show (1 : Matrix m m ℂ) * B z = B z * 1 by simp)
        (G.triangular z hz).isUnit_det (G.triangular _ (mul_mem_stokesDomain hz)).isUnit_det⟩
@[simp] theorem val_inv (G : StokesGaugeSection μ A B U) (z : ℂ) : G.inv.val z = (G.val z)⁻¹ :=
  (rfl)
@[simp] theorem restrict_inv (h : V ≤ U) (G : StokesGaugeSection μ A B U) :
    G.inv.restrict h = (G.restrict h).inv :=
  ext fun _ hz ↦ by simp only [val_restrict h _ hz, val_inv]

/-- View an automorphism gauge as a section of the Stokes group sheaf. -/
def toStokesSection (G : StokesGaugeSection μ B B U) : StokesSection μ B U :=
  ⟨G.val, G.outside, G.triangular, G.analytic, G.horizontal⟩

@[simp] theorem val_toStokesSection (G : StokesGaugeSection μ B B U) (z : ℂ) :
    G.toStokesSection.val z = G.val z := (rfl)

/-- View a Stokes group section as a gauge from the model to itself. -/
def ofStokesSection (S : StokesSection μ B U) : StokesGaugeSection μ B B U :=
  ⟨S.val, S.outside, S.triangular, S.analytic, S.horizontal⟩

@[simp] theorem val_ofStokesSection (S : StokesSection μ B U) (z : ℂ) :
    (ofStokesSection S).val z = S.val z := (rfl)

/-- Left action of the Stokes group sections for `B` on local gauges from `A` to `B`. -/
instance : MulAction (StokesSection μ B U) (StokesGaugeSection μ A B U) where
  smul S G := (ofStokesSection S).comp G
  one_smul G := ext fun z _ ↦ by
    change ((ofStokesSection 1).comp G).val z = _
    simp only [val_comp, val_ofStokesSection, StokesSection.val_one, Matrix.one_mul]
  mul_smul S T G := ext fun z _ ↦ by
    change ((ofStokesSection (S * T)).comp G).val z =
      ((ofStokesSection S).comp ((ofStokesSection T).comp G)).val z
    simp only [val_comp, val_ofStokesSection, StokesSection.val_mul, Matrix.mul_assoc]
@[simp] theorem val_smul (S : StokesSection μ B U) (G : StokesGaugeSection μ A B U) (z : ℂ) :
    (S • G).val z = S.val z * G.val z := by
  change ((ofStokesSection S).comp G).val z = _
  rw [val_comp, val_ofStokesSection]
@[simp] theorem restrict_smul (h : V ≤ U) (S : StokesSection μ B U)
    (G : StokesGaugeSection μ A B U) :
    (S • G).restrict h = StokesSection.restrict h S • G.restrict h := ext fun _ hz ↦ by
  rw [val_restrict h _ hz, val_smul, val_smul, StokesSection.val_restrict h S hz,
    val_restrict h G hz]
theorem smul_comp (S : StokesSection μ A₃ U) (G : StokesGaugeSection μ A₂ A₃ U)
    (H : StokesGaugeSection μ A₁ A₂ U) : (S • G).comp H = S • (G.comp H) :=
  ext fun _ _ ↦ by simp only [val_comp, val_smul, Matrix.mul_assoc]
/-- The unique Stokes section sending `G₂` to `G₁` under left multiplication. -/
def sdiv (G₁ G₂ : StokesGaugeSection μ A B U) : StokesSection μ B U :=
  (G₁.comp G₂.inv).toStokesSection
@[simp] theorem val_sdiv (G₁ G₂ : StokesGaugeSection μ A B U) (z : ℂ) :
    (G₁.sdiv G₂).val z = G₁.val z * (G₂.val z)⁻¹ := (rfl)
@[simp] theorem sdiv_smul (G₁ G₂ : StokesGaugeSection μ A B U) : G₁.sdiv G₂ • G₂ = G₁ :=
  ext fun _ hz ↦ by
    rw [val_smul, val_sdiv, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (G₂.triangular _ hz).isUnit_det, Matrix.mul_one]
@[simp] theorem smul_sdiv (S : StokesSection μ B U) (G : StokesGaugeSection μ A B U) :
    (S • G).sdiv G = S := StokesSection.ext fun _ hz ↦ by
  rw [val_sdiv, val_smul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (G.triangular _ hz).isUnit_det, Matrix.mul_one]
/-- The inverse of a pole-bounded gauge `F : StokesGauge q ν A B c` is a holomorphic local gauge
section from `A` to `B` on `stokesOpen hq c`. -/
def ofStokesGaugeInv (hq : ‖(q : ℂ)‖ < 1) {ν : m → ℤ} {c : ℂˣ}
    (F : StokesGauge q ν A B c) : StokesGaugeSection ν A B (stokesOpen hq c) :=
  have hdom := stokesDomain_stokesOpen hq c
  ofLocal (fun z ↦ (F.val z)⁻¹) (fun _ hz ↦ (F.bound.blockUnitriangular (hdom ▸ hz)).inv)
    (fun i j z hz ↦ AnalyticAt.matrix_inv_apply
      (fun a b ↦ F.bound.analyticOnNhd hq a b z (hdom ▸ hz))
      (F.bound.blockUnitriangular (hdom ▸ hz)).isUnit_det.ne_zero i j)
    (fun z hz ↦ by
      simpa only [mul_one] using Matrix.nonsing_inv_mul_mul_eq_mul_nonsing_inv_mul
        (F.intertwines z (hdom ▸ hz)) (show (1 : Matrix m m ℂ) * A z = A z * 1 by simp)
        (F.bound.blockUnitriangular (hdom ▸ hz)).isUnit_det
        (F.bound.blockUnitriangular
          ((mul_mem_admissibleDomain_iff q.ne_zero c.ne_zero).mpr (hdom ▸ hz))).isUnit_det)
@[simp] theorem val_ofStokesGaugeInv (hq : ‖(q : ℂ)‖ < 1) {ν : m → ℤ} {c : ℂˣ}
    (F : StokesGauge q ν A B c) (hz : z ≠ 0 ∧ multTheta (q : ℂ) (z / (c : ℂ)) ≠ 0) :
    (ofStokesGaugeInv hq F).val z = (F.val z)⁻¹ := by
  unfold ofStokesGaugeInv
  exact val_ofLocal _ _ _ _ (by simpa using hz)
/-- The transition section between two pole-bounded gauges matches the difference of their
associated inverse gauge sections on every open inside the overlap. -/
@[simp] theorem sdiv_restrict_ofStokesGaugeInv (hq : ‖(q : ℂ)‖ < 1) {ν : m → ℤ} {c d : ℂˣ}
    (F : StokesGauge q ν A B c) (G : StokesGauge q ν A B d)
    (hc : U ≤ stokesOpen hq c) (hd : U ≤ stokesOpen hq d) :
    ((ofStokesGaugeInv hq F).restrict hc).sdiv ((ofStokesGaugeInv hq G).restrict hd) =
      StokesSection.transition F G hc hd := StokesSection.ext fun z hz ↦ by
  have hzG := stokesDomain_mono hd hz
  have hdetG := (G.bound.blockUnitriangular (stokesDomain_stokesOpen hq d ▸ hzG)).isUnit_det
  rw [val_sdiv, val_restrict hc _ hz, val_restrict hd _ hz,
    val_ofStokesGaugeInv hq F (by simpa using stokesDomain_mono hc hz),
    val_ofStokesGaugeInv hq G (by simpa using hzG),
    Matrix.nonsing_inv_nonsing_inv _ hdetG, StokesSection.val_transition F G hc hd hz,
    stokesTransition_apply]

end StokesGaugeSection

end GaugeSections

/-! ### The gauge sheaf and Stokes torsor -/

section Torsor

variable {m : Type u} [Fintype m] [DecidableEq m] {q : ℂˣ} {α : Type*} [LinearOrder α]

/-- Presheaf of local holomorphic block upper-unitriangular gauges from `A` to `B`. Exposed so
that restriction maps have source and target the types of sections. -/
@[expose] def stokesGaugePresheaf (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ) :
    TopCat.Presheaf (Type u) (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) where
  obj U := StokesGaugeSection μ A B U.unop
  map h := ↾StokesGaugeSection.restrict h.unop.le
  map_id _ := ConcreteCategory.ext_apply fun G ↦ StokesGaugeSection.restrict_rfl G
  map_comp f g := ConcreteCategory.ext_apply fun G ↦
    (StokesGaugeSection.restrict_restrict f.unop.le g.unop.le G).symm

/-- Objects of the gauge presheaf are types of local gauge sections. -/
theorem stokesGaugePresheaf_obj (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesGaugePresheaf q μ A B).obj U = StokesGaugeSection μ A B U.unop := (rfl)

/-- Presheaf restriction is restriction of local gauges. -/
@[simp] theorem stokesGaugePresheaf_map_apply (q : ℂˣ) (μ : m → α)
    (A B : ℂ → Matrix m m ℂ) {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ}
    (f : U ⟶ V) (G : StokesGaugeSection μ A B U.unop) :
    (stokesGaugePresheaf q μ A B).map f G = G.restrict f.unop.le := (rfl)

open StokesGaugeSection in
/-- Local holomorphic block upper-unitriangular gauges glue uniquely over open covers. -/
theorem stokesGaugePresheaf_isSheaf (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ) :
    (stokesGaugePresheaf q μ A B).IsSheaf := by
  classical
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun κ W sf hc ↦ ?_
  let S : ∀ i, StokesGaugeSection μ A B (W i) := sf
  have agree (i j : κ) (z : ℂ) (hi : z ∈ stokesDomain (W i)) (hj : z ∈ stokesDomain (W j)) :
      (S i).val z = (S j).val z := by
    have hz := mem_stokesDomain_inf.mpr ⟨hi, hj⟩
    exact (val_restrict inf_le_left (S i) hz).symm.trans <|
      (congrArg (fun T : StokesGaugeSection μ A B (W i ⊓ W j) ↦ T.val z) (hc i j)).trans
        (val_restrict inf_le_right (S j) hz)
  let D := fun i ↦ stokesDomain (W i)
  let G := Set.iUnionLift D (fun i z ↦ (S i).val z) agree (⋃ i, D i) Subset.rfl
  let F := Function.extend Subtype.val G (fun _ ↦ 1)
  have he i z (hz : z ∈ D i) : F z = (S i).val z :=
    (Subtype.val_injective.extend_apply G (fun _ ↦ 1) ⟨z, mem_iUnion.mpr ⟨i, hz⟩⟩).trans
      (Set.iUnionLift_of_mem _ hz)
  have ht z (hz : z ∈ stokesDomain (iSup W)) : (F z).BlockUnitriangular μ := by
    obtain ⟨i, hi⟩ := mem_stokesDomain_iSup.mp hz; rw [he i z hi]; exact (S i).triangular z hi
  have ha a b z (hz : z ∈ stokesDomain (iSup W)) : AnalyticAt ℂ (fun w ↦ F w a b) z := by
    obtain ⟨i, hi⟩ := mem_stokesDomain_iSup.mp hz
    exact ((S i).analytic a b |>.congr (isOpen_stokesDomain _) (g := fun w ↦ F w a b)
      fun w hw ↦ congrArg (fun M ↦ M a b) (he i w hw).symm) z hi
  have hh z (hz : z ∈ stokesDomain (iSup W)) : F ((q : ℂ) * z) * A z = B z * F z := by
    obtain ⟨i, hi⟩ := mem_stokesDomain_iSup.mp hz
    rw [he i z hi, he i _ (mul_mem_stokesDomain hi), (S i).horizontal z hi]
  refine ⟨ofLocal F ht ha hh, fun i ↦ ext fun z hz ↦
      (val_restrict (le_iSup W i) _ hz).trans <|
        (val_ofLocal F ht ha hh (stokesDomain_mono (le_iSup W i) hz)).trans (he i z hz),
    fun T hT ↦ ext fun z hz ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_stokesDomain_iSup.mp hz
  exact (val_restrict (le_iSup W i) T hi).symm.trans <|
    (congrArg (fun P : StokesGaugeSection μ A B (W i) ↦ P.val z) (hT i)).trans
      ((val_ofLocal F ht ha hh hz).trans (he i z hi)).symm

/-- The sheaf of local holomorphic block upper-unitriangular gauges from `A` to `B`. -/
def stokesGaugeSheaf (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ) :
    TopCat.Sheaf (Type u) (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesGaugePresheaf q μ A B, stokesGaugePresheaf_isSheaf q μ A B⟩

@[simp] theorem stokesGaugeSheaf_obj (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ) :
    (stokesGaugeSheaf q μ A B).obj = stokesGaugePresheaf q μ A B := (rfl)

/-- Predicate asserting local existence of holomorphic block upper-unitriangular gauges. -/
abbrev LocallyHasStokesGauge (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ) : Prop :=
  ∀ x : ℂˣ ⧸ Subgroup.zpowers q,
    ∃ U : Opens (ℂˣ ⧸ Subgroup.zpowers q), x ∈ U ∧ Nonempty (StokesGaugeSection μ A B U)
/-- A locally nonempty sheaf of holomorphic block upper-unitriangular gauges is a torsor under
`stokesSheaf q μ B`. -/
def stokesTorsorOfLocallyNonempty (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ)
    (hcov : LocallyHasStokesGauge q μ A B) :
    CategoryTheory.Sheaf.Torsor (stokesSheaf q μ B) where
  sheaf := stokesGaugeSheaf q μ A B
  mulAction U := MulAction.compHom (StokesGaugeSection μ A B U.unop)
    (stokesSheafObjMulEquiv q μ B U).toMonoidHom
  map_smul _ _ f S G :=
    (StokesGaugeSection.restrict_smul f.unop.le _ G).trans
      (congrArg (· • G.restrict f.unop.le) (stokesSheafObjMulEquiv_map q μ B f S).symm)
  coversTop U x hx := by
    obtain ⟨W, hxW, ⟨G⟩⟩ := hcov x
    exact ⟨U ⊓ W, homOfLE inf_le_left,
      ⟨⟨U ⊓ W, ⟨G.restrict inf_le_right⟩⟩, ⟨𝟙 (U ⊓ W)⟩⟩, hx, hxW⟩
  bijective U := Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ ((stokesSheafObjMulEquiv q μ B U).symm (StokesGaugeSection.sdiv x.1 x.2), x.2),
      fun ⟨S, G⟩ ↦ Prod.ext
        ((congrArg (stokesSheafObjMulEquiv q μ B U).symm
          (StokesGaugeSection.smul_sdiv (stokesSheafObjMulEquiv q μ B U S) G)).trans
            (MulEquiv.symm_apply_apply _ _)) rfl,
      fun ⟨G₁, G₂⟩ ↦ Prod.ext
        ((congrArg (fun S : StokesSection μ B U.unop ↦ S •
            (show StokesGaugeSection μ A B U.unop from G₂))
          (MulEquiv.apply_symm_apply (stokesSheafObjMulEquiv q μ B U) _)).trans
            (StokesGaugeSection.sdiv_smul G₁ G₂)) rfl⟩

/-- The underlying sheaf of the Stokes torsor is the sheaf of local gauges. -/
@[simp] theorem stokesTorsorOfLocallyNonempty_sheaf (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ)
    (hcov : LocallyHasStokesGauge q μ A B) :
    (stokesTorsorOfLocallyNonempty q μ A B hcov).sheaf = stokesGaugeSheaf q μ A B := (rfl)

variable {μ : m → α} {A A₁ A₂ B : ℂ → Matrix m m ℂ} {U : Opens (ℂˣ ⧸ Subgroup.zpowers q)}

/-- Identify sections of the Stokes torsor with local holomorphic gauges. -/
def stokesGaugeSectionEquiv (hcov : LocallyHasStokesGauge q μ A B)
    (U : (Opens (ℂˣ ⧸ Subgroup.zpowers q))ᵒᵖ) :
    (stokesTorsorOfLocallyNonempty q μ A B hcov).sheaf.obj.obj U ≃
      StokesGaugeSection μ A B U.unop :=
  Equiv.cast (rfl)

/-- The identification of torsor sections with local gauges commutes with restriction. -/
@[simp] theorem stokesGaugeSectionEquiv_symm_map (hcov : LocallyHasStokesGauge q μ A B)
    {U V : (Opens (ℂˣ ⧸ Subgroup.zpowers q))ᵒᵖ} (f : U ⟶ V)
    (G : StokesGaugeSection μ A B U.unop) :
    (stokesTorsorOfLocallyNonempty q μ A B hcov).sheaf.obj.map f
      ((stokesGaugeSectionEquiv hcov U).symm G) =
        (stokesGaugeSectionEquiv hcov V).symm (G.restrict f.unop.le) := (rfl)

/-- The torsor action is multiplication by the corresponding Stokes gauge section. -/
theorem stokesTorsorOfLocallyNonempty_smul (hcov : LocallyHasStokesGauge q μ A B)
    (U : (Opens (ℂˣ ⧸ Subgroup.zpowers q))ᵒᵖ)
    (S : (stokesSheaf q μ B).obj.obj U) (G : StokesGaugeSection μ A B U.unop) :
    stokesGaugeSectionEquiv hcov U (S • (stokesGaugeSectionEquiv hcov U).symm G) =
      stokesSheafObjMulEquiv q μ B U S • G := (rfl)

/-- The torsor difference in `stokesTorsorOfLocallyNonempty` matches `StokesGaugeSection.sdiv`. -/
theorem stokesSheafObjMulEquiv_sdiv (hcov : LocallyHasStokesGauge q μ A B)
    (G₁ G₂ : StokesGaugeSection μ A B U) : stokesSheafObjMulEquiv q μ B (op U)
      ((stokesTorsorOfLocallyNonempty q μ A B hcov).sdiv
        ((stokesGaugeSectionEquiv hcov (op U)).symm G₁)
        ((stokesGaugeSectionEquiv hcov (op U)).symm G₂)) = G₁.sdiv G₂ := by
  have he := congrArg (stokesGaugeSectionEquiv hcov (op U))
    ((stokesTorsorOfLocallyNonempty q μ A B hcov).sdiv_smul
      ((stokesGaugeSectionEquiv hcov (op U)).symm G₁)
      ((stokesGaugeSectionEquiv hcov (op U)).symm G₂))
  rw [stokesTorsorOfLocallyNonempty_smul, Equiv.apply_symm_apply] at he
  exact (StokesGaugeSection.smul_sdiv _ G₂).symm.trans (congrArg (·.sdiv G₂) he)
/-- The torsor difference of two inverse pole-bounded gauges equals their transition section. -/
theorem stokesSheafObjMulEquiv_sdiv_ofStokesGaugeInv (hq : ‖(q : ℂ)‖ < 1)
    {ν : m → ℤ} {A B : ℂ → Matrix m m ℂ} {c d : ℂˣ} (hcov : LocallyHasStokesGauge q ν A B)
    (F : StokesGauge q ν A B c) (G : StokesGauge q ν A B d)
    (hc : U ≤ stokesOpen hq c) (hd : U ≤ stokesOpen hq d) : stokesSheafObjMulEquiv q ν B (op U)
      ((stokesTorsorOfLocallyNonempty q ν A B hcov).sdiv (U := op U)
        ((stokesGaugeSectionEquiv hcov (op U)).symm
          ((StokesGaugeSection.ofStokesGaugeInv hq F).restrict hc))
        ((stokesGaugeSectionEquiv hcov (op U)).symm
          ((StokesGaugeSection.ofStokesGaugeInv hq G).restrict hd))) =
      StokesSection.transition F G hc hd := by
  rw [stokesSheafObjMulEquiv_sdiv, StokesGaugeSection.sdiv_restrict_ofStokesGaugeInv]
/-- The cohomology class of the self-gauge torsor is trivial. -/
@[simp] theorem nonabelianH1_mk_stokesTorsorOfLocallyNonempty_self (q : ℂˣ) (μ : m → α)
    (B : ℂ → Matrix m m ℂ) (hcov : LocallyHasStokesGauge q μ B B) :
    CategoryTheory.Sheaf.NonabelianH1.mk (stokesTorsorOfLocallyNonempty q μ B B hcov) = 1 :=
  CategoryTheory.Sheaf.NonabelianH1.mk_eq_mk_iff.mpr <|
    ((stokesTorsorOfLocallyNonempty q μ B B hcov).nonempty_trivial_iso_of_isTerminal_of_section
      Limits.isTerminalTop ((stokesGaugeSectionEquiv hcov (op ⊤)).symm
        (StokesGaugeSection.id B ⊤))).map Iso.symm
/-- Any torsor with local sections over a cover by direction opens whose differences match
`StokesSection.transition` is isomorphic to `stokesTorsorOfLocallyNonempty`. -/
theorem nonempty_iso_stokesTorsorOfLocallyNonempty_of_sdiv_eq_transition
    {I : Type*} (hq : ‖(q : ℂ)‖ < 1) {ν : m → ℤ} {A B : ℂ → Matrix m m ℂ}
    (c : I → ℂˣ) (hU : ⨆ i, stokesOpen hq (c i) = ⊤) (F : ∀ i, StokesGauge q ν A B (c i))
    (hcov : LocallyHasStokesGauge q ν A B) (Q : CategoryTheory.Sheaf.Torsor (stokesSheaf q ν B))
    (s : ∀ i, Q.sheaf.obj.obj (op (stokesOpen hq (c i))))
    (hs : ∀ ⦃V : Opens (ℂˣ ⧸ Subgroup.zpowers q)⦄ ⦃i j : I⦄
      (a : V ≤ stokesOpen hq (c i)) (b : V ≤ stokesOpen hq (c j)),
      stokesSheafObjMulEquiv q ν B (op V)
        (Q.sdiv (Q.sheaf.obj.map (homOfLE a).op (s i)) (Q.sheaf.obj.map (homOfLE b).op (s j))) =
        StokesSection.transition (F i) (F j) a b) :
    Nonempty (Q ≅ stokesTorsorOfLocallyNonempty q ν A B hcov) := by
  have hY : (Opens.grothendieckTopology (ℂˣ ⧸ Subgroup.zpowers q)).CoversTop
      (fun i ↦ stokesOpen hq (c i)) := fun V x hxV ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ trivial : x ∈ ⨆ i, stokesOpen hq (c i))
    exact ⟨V ⊓ stokesOpen hq (c i), homOfLE inf_le_left, ⟨i, ⟨homOfLE inf_le_right⟩⟩, hxV, hi⟩
  obtain ⟨f, -⟩ := Q.exists_hom_app_eq_of_sdiv_eq
    (Q := stokesTorsorOfLocallyNonempty q ν A B hcov) hY s
    (fun i ↦ (stokesGaugeSectionEquiv hcov (op (stokesOpen hq (c i)))).symm
      (StokesGaugeSection.ofStokesGaugeInv hq (F i)))
    (fun Z i j a b ↦ by
      rw [stokesGaugeSectionEquiv_symm_map, stokesGaugeSectionEquiv_symm_map]
      exact (stokesSheafObjMulEquiv q ν B (op Z)).injective <|
        (hs (leOfHom a) (leOfHom b)).trans
          (stokesSheafObjMulEquiv_sdiv_ofStokesGaugeInv hq hcov (F i) (F j)
            (leOfHom a) (leOfHom b)).symm)
  exact ⟨asIso f⟩

private def homOfGlobalGauge (h₁ : LocallyHasStokesGauge q μ A₁ B)
    (h₂ : LocallyHasStokesGauge q μ A₂ B) (H : StokesGaugeSection (q := q) μ A₁ A₂ ⊤) :
    stokesTorsorOfLocallyNonempty q μ A₁ B h₁ ⟶ stokesTorsorOfLocallyNonempty q μ A₂ B h₂ where
  hom := ObjectProperty.homMk
    { app U := ↾fun (G : StokesGaugeSection μ A₁ B U.unop) ↦ G.comp (H.restrict le_top).inv
      naturality _ _ a := ConcreteCategory.ext_apply fun (G : StokesGaugeSection μ A₁ B _) ↦ by
        exact (show (G.comp (H.restrict le_top).inv).restrict a.unop.le =
            (G.restrict a.unop.le).comp (H.restrict le_top).inv by
          rw [StokesGaugeSection.restrict_comp, StokesGaugeSection.restrict_inv,
            StokesGaugeSection.restrict_restrict]).symm }
  map_smul _ _ G := StokesGaugeSection.smul_comp _ G (H.restrict le_top).inv

private lemma homOfGlobalGauge_app (h₁ : LocallyHasStokesGauge q μ A₁ B)
    (h₂ : LocallyHasStokesGauge q μ A₂ B) (H : StokesGaugeSection (q := q) μ A₁ A₂ ⊤)
    (U : (Opens (ℂˣ ⧸ Subgroup.zpowers q))ᵒᵖ) (G : StokesGaugeSection μ A₁ B U.unop) :
    (homOfGlobalGauge h₁ h₂ H).hom.hom.app U G = G.comp (H.restrict le_top).inv := (rfl)

private def invariantGaugeMap (h₁ : LocallyHasStokesGauge q μ A₁ B)
    (h₂ : LocallyHasStokesGauge q μ A₂ B)
    (φ : stokesTorsorOfLocallyNonempty q μ A₁ B h₁ ⟶
      stokesTorsorOfLocallyNonempty q μ A₂ B h₂) :
    (stokesTorsorOfLocallyNonempty q μ A₁ B h₁).sheaf ⟶ stokesGaugeSheaf q μ A₁ A₂ :=
  ObjectProperty.homMk
    { app U := ↾fun (G : StokesGaugeSection μ A₁ B U.unop) ↦
        (φ.hom.hom.app U G : StokesGaugeSection μ A₂ B U.unop).inv.comp G
      naturality U V a := ConcreteCategory.ext_apply fun (G : StokesGaugeSection μ A₁ B U.unop) ↦ by
        let g : StokesGaugeSection μ A₂ B U.unop := φ.hom.hom.app U G
        have hnat : (φ.hom.hom.app V (G.restrict a.unop.le) : StokesGaugeSection μ A₂ B V.unop) =
            g.restrict a.unop.le := NatTrans.naturality_apply φ.hom.hom a G
        exact (show (g.inv.comp G).restrict a.unop.le =
            (φ.hom.hom.app V (G.restrict a.unop.le) : StokesGaugeSection μ A₂ B V.unop).inv.comp
              (G.restrict a.unop.le) by
          rw [StokesGaugeSection.restrict_comp, StokesGaugeSection.restrict_inv, hnat]).symm }

private lemma invariantGaugeMap_app (h₁ : LocallyHasStokesGauge q μ A₁ B)
    (h₂ : LocallyHasStokesGauge q μ A₂ B)
    (φ : stokesTorsorOfLocallyNonempty q μ A₁ B h₁ ⟶ stokesTorsorOfLocallyNonempty q μ A₂ B h₂)
    (U : (Opens (ℂˣ ⧸ Subgroup.zpowers q))ᵒᵖ) (G : StokesGaugeSection μ A₁ B U.unop) :
    (invariantGaugeMap h₁ h₂ φ).hom.app U G =
      (φ.hom.hom.app U G : StokesGaugeSection μ A₂ B U.unop).inv.comp G := (rfl)

private lemma invariantGaugeMap_smul (h₁ : LocallyHasStokesGauge q μ A₁ B)
    (h₂ : LocallyHasStokesGauge q μ A₂ B)
    (φ : stokesTorsorOfLocallyNonempty q μ A₁ B h₁ ⟶ stokesTorsorOfLocallyNonempty q μ A₂ B h₂)
    (U) (S : (stokesSheaf q μ B).obj.obj U)
    (G : (stokesTorsorOfLocallyNonempty q μ A₁ B h₁).sheaf.obj.obj U) :
    (invariantGaugeMap h₁ h₂ φ).hom.app U (S • G) =
      (invariantGaugeMap h₁ h₂ φ).hom.app U G := by
  let S' := stokesSheafObjMulEquiv q μ B U S
  let g₁ : StokesGaugeSection μ A₁ B U.unop := G
  let g₂ : StokesGaugeSection μ A₂ B U.unop := φ.hom.hom.app U G
  have hsm : (φ.hom.hom.app U (S' • g₁) : StokesGaugeSection μ A₂ B U.unop) = S' • g₂ :=
    φ.map_smul U S G
  have hcancel : (S' • g₂).inv.comp (S' • g₁) = g₂.inv.comp g₁ :=
    StokesGaugeSection.ext fun z hz ↦ by
      simp only [StokesGaugeSection.val_comp, StokesGaugeSection.val_inv,
        StokesGaugeSection.val_smul, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (S'.triangular z hz).isUnit_det]
  exact (invariantGaugeMap_app h₁ h₂ φ U (S' • g₁)).trans <|
    (congrArg (fun T : StokesGaugeSection μ A₂ B U.unop ↦ T.inv.comp (S' • g₁)) hsm).trans <|
      hcancel.trans (invariantGaugeMap_app h₁ h₂ φ U g₁).symm

private lemma homOfGlobalGauge_invariant (h₁ : LocallyHasStokesGauge q μ A₁ B)
    (h₂ : LocallyHasStokesGauge q μ A₂ B)
    (φ : stokesTorsorOfLocallyNonempty q μ A₁ B h₁ ⟶ stokesTorsorOfLocallyNonempty q μ A₂ B h₂) :
    homOfGlobalGauge h₁ h₂
      (((stokesTorsorOfLocallyNonempty q μ A₁ B h₁).exists_sections_eq_of_smul_invariant
        (invariantGaugeMap h₁ h₂ φ) (invariantGaugeMap_smul h₁ h₂ φ)).choose.val (op ⊤)) = φ := by
  let hex := (stokesTorsorOfLocallyNonempty q μ A₁ B h₁).exists_sections_eq_of_smul_invariant
    (invariantGaugeMap h₁ h₂ φ) (invariantGaugeMap_smul h₁ h₂ φ)
  apply CategoryTheory.Sheaf.Torsor.Hom.ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.ext_apply
  intro G
  let g₁ : StokesGaugeSection μ A₁ B U.unop := G
  let g₂ : StokesGaugeSection μ A₂ B U.unop := φ.hom.hom.app U G
  have hres : (hex.choose.val (op ⊤) : StokesGaugeSection μ A₁ A₂ ⊤).restrict le_top =
      g₂.inv.comp g₁ :=
    (hex.choose.property (homOfLE le_top).op).trans <|
      (hex.choose_spec U G).symm.trans (invariantGaugeMap_app h₁ h₂ φ U g₁)
  have heq : g₁.comp (g₂.inv.comp g₁).inv = g₂ := StokesGaugeSection.ext fun z hz ↦ by
    simp only [StokesGaugeSection.val_comp, StokesGaugeSection.val_inv, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ (g₂.triangular z hz).isUnit_det,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (g₁.triangular z hz).isUnit_det, Matrix.one_mul]
  exact (homOfGlobalGauge_app h₁ h₂ (hex.choose.val (op ⊤)) U g₁).trans <|
    (congrArg (fun T : StokesGaugeSection μ A₁ A₂ U.unop ↦ g₁.comp T.inv) hres).trans heq

private lemma invariant_homOfGlobalGauge (h₁ : LocallyHasStokesGauge q μ A₁ B)
    (h₂ : LocallyHasStokesGauge q μ A₂ B) (H : StokesGaugeSection (q := q) μ A₁ A₂ ⊤) :
    ((stokesTorsorOfLocallyNonempty q μ A₁ B h₁).exists_sections_eq_of_smul_invariant
      (invariantGaugeMap h₁ h₂ (homOfGlobalGauge h₁ h₂ H))
      (invariantGaugeMap_smul h₁ h₂ (homOfGlobalGauge h₁ h₂ H))).choose.val (op ⊤) = H := by
  let hex := (stokesTorsorOfLocallyNonempty q μ A₁ B h₁).exists_sections_eq_of_smul_invariant
    (invariantGaugeMap h₁ h₂ (homOfGlobalGauge h₁ h₂ H))
    (invariantGaugeMap_smul h₁ h₂ (homOfGlobalGauge h₁ h₂ H))
  apply StokesGaugeSection.ext; intro z hz; obtain ⟨hz0, _⟩ := mem_stokesDomain_iff.mp hz
  obtain ⟨W, hxW, ⟨G⟩⟩ := h₁ (QuotientGroup.mk (Units.mk0 z hz0))
  have hzW : z ∈ stokesDomain W := mem_stokesDomain_iff.mpr ⟨hz0, hxW⟩
  let sTop : StokesGaugeSection μ A₁ A₂ ⊤ := hex.choose.val (op ⊤)
  have h4 : sTop.restrict le_top = H.restrict le_top :=
    (hex.choose.property (homOfLE le_top).op).trans <|
      (hex.choose_spec (op W) G).symm.trans <| StokesGaugeSection.ext fun w hw ↦ by
        simp only [invariantGaugeMap_app, homOfGlobalGauge_app, StokesGaugeSection.val_comp,
          StokesGaugeSection.val_inv, Matrix.mul_inv_rev,
          Matrix.nonsing_inv_nonsing_inv _
            (H.triangular w (stokesDomain_mono le_top hw)).isUnit_det,
          StokesGaugeSection.val_restrict le_top H hw,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (G.triangular w hw).isUnit_det, Matrix.mul_one]
  have h5 := congrArg (fun T : StokesGaugeSection μ A₁ A₂ W ↦ T.val z) h4
  rwa [StokesGaugeSection.val_restrict le_top sTop hzW,
    StokesGaugeSection.val_restrict le_top H hzW] at h5

/-- Morphisms between two locally nonempty Stokes gauge torsors correspond bijectively to global
holomorphic block upper-unitriangular gauges `StokesGaugeSection μ A₁ A₂ ⊤`. -/
def stokesTorsorOfLocallyNonemptyHomEquiv
    (h₁ : LocallyHasStokesGauge q μ A₁ B) (h₂ : LocallyHasStokesGauge q μ A₂ B) :
    (stokesTorsorOfLocallyNonempty q μ A₁ B h₁ ⟶ stokesTorsorOfLocallyNonempty q μ A₂ B h₂) ≃
      StokesGaugeSection (q := q) μ A₁ A₂ ⊤ where
  toFun φ :=
    ((stokesTorsorOfLocallyNonempty q μ A₁ B h₁).exists_sections_eq_of_smul_invariant
      (invariantGaugeMap h₁ h₂ φ) (invariantGaugeMap_smul h₁ h₂ φ)).choose.val (op ⊤)
  invFun := homOfGlobalGauge h₁ h₂
  left_inv := homOfGlobalGauge_invariant h₁ h₂
  right_inv := invariant_homOfGlobalGauge h₁ h₂

/-- The global gauge attached to a morphism restricts to the difference between a local gauge
and its image under the morphism. -/
theorem stokesTorsorOfLocallyNonemptyHomEquiv_apply_restrict
    (h₁ : LocallyHasStokesGauge q μ A₁ B) (h₂ : LocallyHasStokesGauge q μ A₂ B)
    (φ : stokesTorsorOfLocallyNonempty q μ A₁ B h₁ ⟶ stokesTorsorOfLocallyNonempty q μ A₂ B h₂)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (G : StokesGaugeSection μ A₁ B U) :
    ((stokesTorsorOfLocallyNonemptyHomEquiv h₁ h₂) φ).restrict le_top =
      (stokesGaugeSectionEquiv h₂ (op U)
        (φ.hom.hom.app (op U) ((stokesGaugeSectionEquiv h₁ (op U)).symm G))).inv.comp G := by
  let hex := (stokesTorsorOfLocallyNonempty q μ A₁ B h₁).exists_sections_eq_of_smul_invariant
    (invariantGaugeMap h₁ h₂ φ) (invariantGaugeMap_smul h₁ h₂ φ)
  exact (hex.choose.property (homOfLE le_top).op).trans <|
    (hex.choose_spec (op U) G).symm.trans (invariantGaugeMap_app h₁ h₂ φ (op U) G)

@[simp] theorem stokesTorsorOfLocallyNonemptyHomEquiv_symm_app
    (h₁ : LocallyHasStokesGauge q μ A₁ B) (h₂ : LocallyHasStokesGauge q μ A₂ B)
    (H : StokesGaugeSection (q := q) μ A₁ A₂ ⊤)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (G : StokesGaugeSection μ A₁ B U) :
    stokesGaugeSectionEquiv h₂ (op U)
      (((stokesTorsorOfLocallyNonemptyHomEquiv h₁ h₂).symm H).hom.hom.app (op U)
        ((stokesGaugeSectionEquiv h₁ (op U)).symm G)) =
      G.comp (H.restrict le_top).inv := (rfl)

/-- Two locally nonempty Stokes gauge torsors have the same class in `NonabelianH1` if and only if
there is a global holomorphic block upper-unitriangular gauge on `ℂˣ` between their systems. -/
theorem nonabelianH1_mk_stokesTorsorOfLocallyNonempty_eq_iff
    (h₁ : LocallyHasStokesGauge q μ A₁ B) (h₂ : LocallyHasStokesGauge q μ A₂ B) :
    CategoryTheory.Sheaf.NonabelianH1.mk (stokesTorsorOfLocallyNonempty q μ A₁ B h₁) =
        CategoryTheory.Sheaf.NonabelianH1.mk (stokesTorsorOfLocallyNonempty q μ A₂ B h₂) ↔
      Nonempty (StokesGaugeSection (q := q) μ A₁ A₂ ⊤) := by
  rw [CategoryTheory.Sheaf.NonabelianH1.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨stokesTorsorOfLocallyNonemptyHomEquiv h₁ h₂ e.hom⟩,
    fun ⟨H⟩ ↦ ⟨asIso ((stokesTorsorOfLocallyNonemptyHomEquiv h₁ h₂).symm H)⟩⟩

/-- A locally nonempty Stokes gauge torsor is trivial if and only if there is a global holomorphic
block upper-unitriangular gauge on `ℂˣ` from `A` to `B`. -/
theorem nonabelianH1_mk_stokesTorsorOfLocallyNonempty_eq_one_iff
    (hcov : LocallyHasStokesGauge q μ A B) :
    CategoryTheory.Sheaf.NonabelianH1.mk (stokesTorsorOfLocallyNonempty q μ A B hcov) = 1 ↔
      Nonempty (StokesGaugeSection (q := q) μ A B ⊤) := by
  have hB : LocallyHasStokesGauge q μ B B := fun _ ↦ ⟨⊤, trivial, ⟨StokesGaugeSection.id B ⊤⟩⟩
  rw [← nonabelianH1_mk_stokesTorsorOfLocallyNonempty_self q μ B hB]
  exact nonabelianH1_mk_stokesTorsorOfLocallyNonempty_eq_iff hcov hB

end Torsor

/-! ### Integral-slope Stokes torsors and cohomology classes -/

section IntegralSlope

variable {m : Type u} [Fintype m] [DecidableEq m]
variable {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)

/-- The canonical meromorphic summation gauge bundled as a `StokesGauge`. -/
def summationStokesGauge (c : ℂˣ)
    (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)
    {A : ℂ → Matrix m m ℂ} (hAd : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hAt : ∀ z ≠ 0, (A z).BlockTriangular μ)
    (hAg : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) :
    StokesGauge q μ A (scaleRowsBySlopeEval μ C.val) c :=
  ⟨summationGauge hq c hC hc hAd hAt hAg,
    fun _ hz ↦ summationGauge_of_notMem _ _ _ _ _ _ _ hz,
    hasSlopePoleBound_summationGauge hq c hC hc hAd hAt hAg,
    fun _ hz ↦ summationGauge_rescale_mul hq c hC hc hAd hAt hAg hz⟩

/-- The entries of the bundled summation gauge are given by `summationGauge`. -/
@[simp] theorem summationStokesGauge_val (c : ℂˣ)
    (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)
    {A : ℂ → Matrix m m ℂ} (hAd : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hAt : ∀ z ≠ 0, (A z).BlockTriangular μ)
    (hAg : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) :
    (summationStokesGauge hq hC c hc hAd hAt hAg).val = summationGauge hq c hC hc hAd hAt hAg :=
  (rfl)

include hq hC in
/-- Every point of `E_q` lies in a direction open carrying a local gauge from `A` to its model. -/
theorem locallyHasStokesGauge_of_differentiableOn {A : ℂ → Matrix m m ℂ}
    (hAd : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hAt : ∀ z ≠ 0, (A z).BlockTriangular μ)
    (hAg : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) :
    LocallyHasStokesGauge q μ A (scaleRowsBySlopeEval μ C.val) := fun x ↦ by
  obtain ⟨c, hnot, hadm⟩ := Units.exists_forall_isAdmissibleDirection_toSquareBlock
    q (fun _ : PUnit.{1} ↦ μ) (C := fun _ : PUnit.{1} ↦ C)
    (fun _ ↦ leviSubgroup_le_blockTriangularGroup hC)
    (s := {QuotientGroup.mk (-1 : ℂˣ) * x}) (Set.countable_singleton _)
  have hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c := by
    simpa only [coe_leviDiagBlock] using hadm PUnit.unit
  have hx : x ∈ stokesOpen hq c := by
    rw [mem_stokesOpen]; intro heq; apply hnot
    rw [Set.mem_singleton_iff, heq, ← QuotientGroup.mk_mul]; simp
  exact ⟨stokesOpen hq c, hx,
    ⟨StokesGaugeSection.ofStokesGaugeInv hq (summationStokesGauge hq hC c hc hAd hAt hAg)⟩⟩

/-- The Stokes torsor attached to a holomorphic integral-slope system `A` with graded model
`scaleRowsBySlopeEval μ C.val`. -/
def stokesTorsor {A : ℂ → Matrix m m ℂ} (hAd : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hAt : ∀ z ≠ 0, (A z).BlockTriangular μ)
    (hAg : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) :
    CategoryTheory.Sheaf.Torsor (stokesSheaf q μ (scaleRowsBySlopeEval μ C.val)) :=
  stokesTorsorOfLocallyNonempty q μ A _
    (locallyHasStokesGauge_of_differentiableOn hq hC hAd hAt hAg)

/-- The Stokes torsor of a system is the torsor of its local holomorphic gauges to its model. -/
theorem stokesTorsor_eq {A : ℂ → Matrix m m ℂ}
    (hAd : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hAt : ∀ z ≠ 0, (A z).BlockTriangular μ)
    (hAg : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) :
    stokesTorsor hq hC hAd hAt hAg = stokesTorsorOfLocallyNonempty q μ A _
      (locallyHasStokesGauge_of_differentiableOn hq hC hAd hAt hAg) := (rfl)

/-- The pointed Stokes class in `H¹(E_q, Λ_I(A₀))` of a holomorphic integral-slope system `A`. -/
def stokesClass {A : ℂ → Matrix m m ℂ} (hAd : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hAt : ∀ z ≠ 0, (A z).BlockTriangular μ)
    (hAg : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) :
    CategoryTheory.Sheaf.NonabelianH1 (stokesSheaf q μ (scaleRowsBySlopeEval μ C.val)) :=
  CategoryTheory.Sheaf.NonabelianH1.mk (stokesTorsor hq hC hAd hAt hAg)

/-- The graded model itself has trivial Stokes class. -/
@[simp] theorem stokesClass_scaleRowsBySlopeEval :
    stokesClass hq hC (A := scaleRowsBySlopeEval μ C.val)
      (differentiableOn_scaleRowsBySlopeEval μ C.val)
      (fun z _ ↦ blockTriangular_scaleRowsBySlopeEval μ
        (blockTriangular_val_of_mem_leviSubgroup hC) z) (fun _ _ _ _ _ ↦ rfl) = 1 :=
  nonabelianH1_mk_stokesTorsorOfLocallyNonempty_self q μ (scaleRowsBySlopeEval μ C.val) _

/-- Two systems with the same graded model have equal Stokes classes iff there is a holomorphic
block upper-unitriangular gauge on `ℂˣ` from `A₁` to `A₂`. -/
theorem stokesClass_eq_iff {A₁ A₂ : ℂ → Matrix m m ℂ}
    (h₁d : ∀ i j, DifferentiableOn ℂ (fun z ↦ A₁ z i j) {0}ᶜ)
    (h₁t : ∀ z ≠ 0, (A₁ z).BlockTriangular μ)
    (h₁g : ∀ z ≠ 0, ∀ i j, μ i = μ j → A₁ z i j = scaleRowsBySlopeEval μ C.val z i j)
    (h₂d : ∀ i j, DifferentiableOn ℂ (fun z ↦ A₂ z i j) {0}ᶜ)
    (h₂t : ∀ z ≠ 0, (A₂ z).BlockTriangular μ)
    (h₂g : ∀ z ≠ 0, ∀ i j, μ i = μ j → A₂ z i j = scaleRowsBySlopeEval μ C.val z i j) :
    stokesClass hq hC h₁d h₁t h₁g = stokesClass hq hC h₂d h₂t h₂g ↔
      Nonempty (StokesGaugeSection (q := q) μ A₁ A₂ ⊤) :=
  nonabelianH1_mk_stokesTorsorOfLocallyNonempty_eq_iff _ _

/-- A system has trivial Stokes class iff there is a holomorphic block upper-unitriangular gauge
on `ℂˣ` from the system to its graded model. -/
theorem stokesClass_eq_one_iff {A : ℂ → Matrix m m ℂ}
    (hAd : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hAt : ∀ z ≠ 0, (A z).BlockTriangular μ)
    (hAg : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) :
    stokesClass hq hC hAd hAt hAg = 1 ↔
      Nonempty (StokesGaugeSection (q := q) μ A (scaleRowsBySlopeEval μ C.val) ⊤) :=
  nonabelianH1_mk_stokesTorsorOfLocallyNonempty_eq_one_iff _

end IntegralSlope

/-! ### Birkhoff–Guenther Stokes torsors and injectivity -/

section BirkhoffGuenther

variable {m : Type u} [Fintype m] [DecidableEq m]
variable {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)

private lemma sum_eq_two_slopes {m : Type u} [Fintype m] (μ : m → ℤ) (f : m → ℂ)
    {a b : ℤ} (hab : a ≠ b) (hvan : ∀ k : m, μ k ≠ a → μ k ≠ b → f k = 0) :
    ∑ k : m, f k = (∑ k : {k // μ k = a}, f k.val) + (∑ k : {k // μ k = b}, f k.val) := by
  classical
  have hd : Disjoint (Finset.univ.filter fun k : m ↦ μ k = a)
      (Finset.univ.filter fun k : m ↦ μ k = b) :=
    Finset.disjoint_filter.mpr fun _ _ ha hb ↦ hab (ha.symm.trans hb)
  have hsub (c : ℤ) : (∑ k : {k // μ k = c}, f k.val) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ μ k = c), f k :=
    (Finset.sum_subtype (Finset.univ.filter fun k ↦ μ k = c) (by simp) f).symm
  rw [hsub a, hsub b, ← Finset.sum_union hd]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
  exact hvan k hk.1 hk.2

private lemma birkhoffGuenther_entry_mul {u v : meromorphicGerms.BirkhoffGuentherParam μ ℂ}
    (H : StokesGaugeSection (q := q) μ (birkhoffGuentherEval μ C.val u)
      (birkhoffGuentherEval μ C.val v) ⊤) {d : ℕ} {a b : ℤ} (hab : b - a = (d : ℤ)) (hd : 0 < d)
    (ih : ∀ i j, 0 < μ j - μ i → μ j - μ i < (d : ℤ) → ∀ z ≠ 0, H.val z i j = 0)
    {z : ℂ} (hz : z ≠ 0) (i : {i // μ i = a}) (j : {j // μ j = b}) :
    birkhoffGuentherEval μ C.val u z i.val j.val +
        z ^ (-b) * ∑ k : {k // μ k = b}, H.val ((q : ℂ) * z) i.val k.val * C.val k.val j.val =
      z ^ (-a) * ∑ k : {k // μ k = a}, C.val i.val k.val * H.val z k.val j.val +
        birkhoffGuentherEval μ C.val v z i.val j.val := by
  have hztop : z ∈ stokesDomain (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :=
    mem_stokesDomain_iff.mpr ⟨hz, trivial⟩
  have htriH := H.triangular z hztop; have htriHq := H.triangular _ (mul_mem_stokesDomain hztop)
  have hi : μ i.val = a := i.property; have hj : μ j.val = b := j.property
  have hmul := congrArg (fun M : Matrix m m ℂ ↦ M i.val j.val) (H.horizontal z hztop)
  simp only [Matrix.mul_apply] at hmul
  rw [sum_eq_two_slopes μ _ (by omega : a ≠ b) fun k hka hkb ↦ by
      by_cases h1 : μ k < μ i.val; · simp [htriHq.blockTriangular h1]
      by_cases h2 : μ j.val < μ k; · simp [blockTriangular_birkhoffGuentherEval μ C.val u z h2]
      exact by simp [ih i.val k (by omega) (by omega) _ (mul_ne_zero q.ne_zero hz)],
    sum_eq_two_slopes μ _ (by omega : a ≠ b) fun k hka hkb ↦ by
      by_cases h1 : μ k < μ i.val; · simp [blockTriangular_birkhoffGuentherEval μ C.val v z h1]
      by_cases h2 : μ j.val < μ k; · simp [htriH.blockTriangular h2]
      exact by simp [ih k j.val (by omega) (by omega) z hz]] at hmul
  have hL1 : ∑ k : {k // μ k = a}, H.val ((q : ℂ) * z) i.val k.val *
      birkhoffGuentherEval μ C.val u z k.val j.val =
      birkhoffGuentherEval μ C.val u z i.val j.val := (Finset.sum_eq_single i (fun k _ hki ↦ by
    rw [htriHq.apply_of_eq (hi.trans k.property.symm),
      Matrix.one_apply_ne (Subtype.coe_ne_coe.mpr hki.symm), zero_mul]) (by simp)).trans
      (by simp [htriHq.apply_of_eq rfl])
  have hR2 : ∑ k : {k // μ k = b}, birkhoffGuentherEval μ C.val v z i.val k.val *
      H.val z k.val j.val = birkhoffGuentherEval μ C.val v z i.val j.val :=
    (Finset.sum_eq_single j (fun k _ hkj ↦ by
      rw [htriH.apply_of_eq (k.property.trans hj.symm),
        Matrix.one_apply_ne (Subtype.coe_ne_coe.mpr hkj), mul_zero]) (by simp)).trans
      (by simp [htriH.apply_of_eq rfl])
  have hL2 : ∑ k : {k // μ k = b}, H.val ((q : ℂ) * z) i.val k.val *
      birkhoffGuentherEval μ C.val u z k.val j.val =
      z ^ (-b) * ∑ k : {k // μ k = b}, H.val ((q : ℂ) * z) i.val k.val * C.val k.val j.val := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [birkhoffGuentherEval_apply_of_eq _ _ _ _ (k.property.trans hj.symm), k.property]; ring
  have hR1 : ∑ k : {k // μ k = a}, birkhoffGuentherEval μ C.val v z i.val k.val *
      H.val z k.val j.val =
      z ^ (-a) * ∑ k : {k // μ k = a}, C.val i.val k.val * H.val z k.val j.val := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [birkhoffGuentherEval_apply_of_eq _ _ _ _ (hi.trans k.property.symm), hi]; ring
  rwa [hL1, hL2, hR1, hR2] at hmul

private lemma birkhoffGuenther_block_eq {u v : meromorphicGerms.BirkhoffGuentherParam μ ℂ}
    (H : StokesGaugeSection (q := q) μ (birkhoffGuentherEval μ C.val u)
      (birkhoffGuentherEval μ C.val v) ⊤) {d : ℕ} (hd : 0 < d) {a b : ℤ} (hab : b - a = (d : ℤ))
    (ih : ∀ i j, 0 < μ j - μ i → μ j - μ i < (d : ℤ) → ∀ z ≠ 0, H.val z i j = 0)
    {z : ℂ} (hz : z ≠ 0) :
    ((H.val ((q : ℂ) * z)).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = b)) * (leviDiagBlock hC b).val -
        z ^ d • ((leviDiagBlock hC a).val *
          ((H.val z).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = b))) =
      ∑ r : Fin d, z ^ (r : ℕ) • Matrix.of fun (i : {i // μ i = a}) (j : {j // μ j = b}) ↦
        v i.val j.val (Fin.cast (by rw [j.property, i.property, hab]; simp) r) -
          u i.val j.val (Fin.cast (by rw [j.property, i.property, hab]; simp) r) := by
  ext i j; have hj : μ j.val = b := j.property
  have hgap : (μ j.val - μ i.val).toNat = d := by have := i.property; omega
  have hscaled := congrArg (z ^ b * ·) (birkhoffGuenther_entry_mul H hab hd ih hz i j)
  have hzba : z ^ b * z ^ (-a) = z ^ d := by
    rw [← zpow_add₀ hz, ← zpow_natCast, show b + -a = (d : ℤ) by omega]
  have hzbb : z ^ b * z ^ (-b) = 1 := by rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  have hcast (w : meromorphicGerms.BirkhoffGuentherParam μ ℂ) :
      z ^ b * birkhoffGuentherEval μ C.val w z i.val j.val =
        ∑ r : Fin d, z ^ (r : ℕ) * w i.val j.val (Fin.cast hgap.symm r) := by
    rw [birkhoffGuentherEval_apply_of_lt _ _ _ _ (by omega), Finset.mul_sum,
      ← (finCongr hgap.symm).sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hzexp : z ^ b * z ^ ((r : ℤ) - μ j.val) = z ^ (r : ℕ) := by
      rw [hj, ← zpow_add₀ hz, ← zpow_natCast]; congr 1; ring
    simp only [finCongr_apply, Fin.val_cast]
    linear_combination w i.val j.val (Fin.cast hgap.symm r) * hzexp
  simp only [mul_add, ← mul_assoc, hzbb, hzba, one_mul, hcast] at hscaled
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.of_apply, smul_eq_mul, leviDiagBlock_val_apply, Matrix.toBlock_apply,
    mul_sub, Finset.sum_sub_distrib]
  linear_combination hscaled

include hq hC in
/-- A global holomorphic block upper-unitriangular gauge between two Birkhoff–Guenther normal
forms with the same graded model forces equal coordinates and equals `1` on `ℂˣ`. -/
theorem eq_and_val_eq_one_of_stokesGaugeSection_birkhoffGuentherEval
    {u v : meromorphicGerms.BirkhoffGuentherParam μ ℂ}
    (H : StokesGaugeSection (q := q) μ (birkhoffGuentherEval μ C.val u)
      (birkhoffGuentherEval μ C.val v) ⊤) : u = v ∧ ∀ z ≠ 0, H.val z = 1 := by
  have hind (d : ℕ) :
      (∀ i j, 0 < μ j - μ i → μ j - μ i ≤ (d : ℤ) → ∀ z ≠ 0, H.val z i j = 0) ∧
      (∀ i j, μ j - μ i ≤ (d : ℤ) → ∀ r, u i j r = v i j r) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd : d = 0
      · subst hd; exact ⟨fun _ _ h1 h2 ↦ by omega, fun _ _ hle r ↦ absurd r.isLt (by omega)⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have ih_val (i j : m) (h1 : 0 < μ j - μ i) (h2 : μ j - μ i < (d : ℤ)) z hz :
          H.val z i j = 0 := (ih (d - 1) (by omega)).1 i j h1 (by omega) z hz
      have hblock a b (hab : b - a = (d : ℤ)) :=
        eqOn_zero_and_coeff_eq_zero_of_differentiableOn_rescale_mul_sub_pow_mul
          hq hdpos (leviDiagBlock hC a).isUnit (leviDiagBlock hC b).isUnit
          (fun (i : {i // μ i = a}) (j : {j // μ j = b}) z hz ↦ (H.analytic i.val j.val z
            (mem_stokesDomain_iff.mpr ⟨hz, trivial⟩)).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ birkhoffGuenther_block_eq hC H hdpos hab ih_val hz)
      refine ⟨fun i j h1 h2 z hz ↦ ?_, fun i j hle r ↦ ?_⟩
      · by_cases heq : μ j - μ i = (d : ℤ)
        · exact congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, rfl⟩) ((hblock (μ i) (μ j) heq).1 hz)
        · exact ih_val i j h1 (by omega) z hz
      · by_cases heq : μ j - μ i = (d : ℤ)
        · have h0 := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, rfl⟩)
            ((hblock (μ i) (μ j) heq).2 (Fin.cast (by rw [heq]; simp) r))
          simp only [Matrix.of_apply, Matrix.zero_apply, Fin.cast_cast, Fin.cast_eq_self] at h0
          exact (sub_eq_zero.mp h0).symm
        · exact (ih (d - 1) (by omega)).2 i j (by omega) r
  refine ⟨funext fun i ↦ funext fun j ↦ funext fun r ↦ (hind (μ j - μ i).toNat).2 i j (by omega) r,
    fun z hz ↦ Matrix.ext fun i j ↦ ?_⟩
  have htri := H.triangular z (mem_stokesDomain_iff.mpr ⟨hz, trivial⟩)
  rcases lt_trichotomy (μ i) (μ j) with hlt | heq | hgt
  · rw [(hind (μ j - μ i).toNat).1 i j (by omega) (by omega) z hz,
      Matrix.one_apply_ne (fun h ↦ hlt.ne (congrArg μ h))]
  · exact htri.apply_of_eq heq
  · rw [htri.blockTriangular hgt, Matrix.one_apply_ne (fun h ↦ hgt.ne' (congrArg μ h))]

include hq hC in
private lemma birkhoffGuenther_locallyHas (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) :
    LocallyHasStokesGauge q μ (birkhoffGuentherEval μ C.val u) (scaleRowsBySlopeEval μ C.val) :=
  locallyHasStokesGauge_of_differentiableOn hq hC (differentiableOn_birkhoffGuentherEval μ C.val u)
    (fun z _ ↦ blockTriangular_birkhoffGuentherEval μ C.val u z)
    (fun z _ i j h ↦ (birkhoffGuentherEval_apply_of_eq μ C.val u z h).trans
      (scaleRowsBySlopeEval_apply μ C.val z i j).symm)

include hq hC in
/-- The Stokes torsor attached to a Birkhoff–Guenther normal form with parameters `u`. -/
def birkhoffGuentherStokesTorsor (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) :
    CategoryTheory.Sheaf.Torsor (stokesSheaf q μ (scaleRowsBySlopeEval μ C.val)) :=
  stokesTorsorOfLocallyNonempty q μ _ _ (birkhoffGuenther_locallyHas hq hC u)
include hq hC in
/-- The pointed Stokes class attached to a Birkhoff–Guenther normal form with parameters `u`. -/
def birkhoffGuentherStokesClass (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) :
    CategoryTheory.Sheaf.NonabelianH1 (stokesSheaf q μ (scaleRowsBySlopeEval μ C.val)) :=
  CategoryTheory.Sheaf.NonabelianH1.mk (birkhoffGuentherStokesTorsor hq hC u)

/-- The class of a Birkhoff–Guenther normal form is the Stokes class of its evaluated system. -/
theorem birkhoffGuentherStokesClass_eq_stokesClass
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) :
    birkhoffGuentherStokesClass hq hC u = stokesClass hq hC
      (differentiableOn_birkhoffGuentherEval μ C.val u)
      (fun z _ ↦ blockTriangular_birkhoffGuentherEval μ C.val u z)
      (fun z _ i j h ↦ (birkhoffGuentherEval_apply_of_eq μ C.val u z h).trans
        (scaleRowsBySlopeEval_apply μ C.val z i j).symm) := (rfl)

include hq hC in
/-- The split system (zero Birkhoff–Guenther parameters) maps to the trivial Stokes class. -/
@[simp] theorem birkhoffGuentherStokesClass_zero : birkhoffGuentherStokesClass hq hC 0 = 1 := by
  have hdiag : C.val.blockDiagonalPart μ = C.val := Matrix.ext fun i j ↦ by
    by_cases h : μ i = μ j
    · simp [Matrix.blockDiagonalPart_apply, h]
    · simp [Matrix.blockDiagonalPart_apply, h, (mem_leviSubgroup μ).mp hC i j h]
  rw [birkhoffGuentherStokesClass, birkhoffGuentherStokesTorsor,
    nonabelianH1_mk_stokesTorsorOfLocallyNonempty_eq_one_iff]
  exact ⟨StokesGaugeSection.ofLocal (fun _ ↦ 1) (fun _ _ ↦ Matrix.blockUnitriangular_one)
    (fun _ _ _ _ ↦ analyticAt_const) fun _ _ ↦ by simp [hdiag]⟩
include hq hC in
/-- At most one morphism exists between Stokes torsors of Birkhoff–Guenther normal forms. -/
theorem subsingleton_hom_birkhoffGuentherStokesTorsor
    (u v : meromorphicGerms.BirkhoffGuentherParam μ ℂ) :
    Subsingleton (birkhoffGuentherStokesTorsor hq hC u ⟶ birkhoffGuentherStokesTorsor hq hC v) :=
  ⟨fun _ _ ↦ (stokesTorsorOfLocallyNonemptyHomEquiv
      (birkhoffGuenther_locallyHas hq hC u) (birkhoffGuenther_locallyHas hq hC v)).injective <|
    StokesGaugeSection.ext fun z hz ↦
      ((eq_and_val_eq_one_of_stokesGaugeSection_birkhoffGuentherEval hq hC _).2 z
        (ne_zero_of_mem_stokesDomain hz)).trans
      ((eq_and_val_eq_one_of_stokesGaugeSection_birkhoffGuentherEval hq hC _).2 z
        (ne_zero_of_mem_stokesDomain hz)).symm⟩
include hq hC in
/-- The Stokes cohomology class map is injective on Birkhoff–Guenther coordinates. -/
theorem birkhoffGuentherStokesClass_injective :
    Function.Injective (birkhoffGuentherStokesClass hq hC) := fun _ _ huv ↦ by
  rw [birkhoffGuentherStokesClass, birkhoffGuentherStokesClass, birkhoffGuentherStokesTorsor,
    birkhoffGuentherStokesTorsor, nonabelianH1_mk_stokesTorsorOfLocallyNonempty_eq_iff] at huv
  exact (eq_and_val_eq_one_of_stokesGaugeSection_birkhoffGuentherEval hq hC huv.some).1
include hq hC in
/-- Two Birkhoff–Guenther normal forms have the same Stokes class iff their coordinates agree. -/
@[simp] theorem birkhoffGuentherStokesClass_inj
    {u v : meromorphicGerms.BirkhoffGuentherParam μ ℂ} :
    birkhoffGuentherStokesClass hq hC u = birkhoffGuentherStokesClass hq hC v ↔ u = v :=
  (birkhoffGuentherStokesClass_injective hq hC).eq_iff
include hq hC in
/-- A Birkhoff–Guenther normal form has trivial Stokes class iff its coordinates are zero. -/
@[simp] theorem birkhoffGuentherStokesClass_eq_one_iff
    {u : meromorphicGerms.BirkhoffGuentherParam μ ℂ} :
    birkhoffGuentherStokesClass hq hC u = 1 ↔ u = 0 := by
  rw [← birkhoffGuentherStokesClass_zero hq hC, birkhoffGuentherStokesClass_inj]

end BirkhoffGuenther

end TauCeti
