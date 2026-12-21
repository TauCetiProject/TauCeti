/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Data.Set.UnionLift
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Analysis.Normed.Field.ZPowers
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Stokes.Transition
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
public import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# The integral-slope Stokes sheaf

Over an open `U` of the quotient of the punctured plane by powers of `q`, a local gauge
`StokesGaugeSection μ A B U` is a holomorphic block unitriangular matrix `G` on the lifted open
with `G(qz) A(z) = B(z) G(z)`. Each lifted open is invariant under multiplication by `q`,
so this equation is local on the quotient. The type-valued presheaf `stokesGaugePresheaf`
glues local gauges uniquely (`stokesGaugePresheaf_isSheaf`) and defines the type-valued sheaf
`stokesGaugeSheaf`.

Stokes sections are gauges with `A = B`. They form the group sheaf `stokesSheaf`, whose sections
are identified with the local gauge group by `stokesSheafObjMulEquiv`.

For contracting `q`, the direction open `stokesOpen hq c` excludes the class of `-c`.
Two pole-bounded gauges intertwining the same systems determine a transition section
on their overlap. These sections satisfy the cocycle identity on triple overlaps.

## References

* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, Ann. Fac. Sci. Toulouse **33** (2024), 647–679, after Corollary 3.4.
  https://doi.org/10.5802/afst.1784
* J.-P. Ramis, J. Sauloy, C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §4.4.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace Topology

namespace TauCeti

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {q : ℂˣ}

/-- The lift of an open of the multiplicative quotient to the punctured plane. -/
def _root_.TopologicalSpace.Opens.stokesDomain (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) : Set ℂ :=
  Units.val '' ((QuotientGroup.mk : ℂˣ → ℂˣ ⧸ Subgroup.zpowers q) ⁻¹' (U : Set _))

open TopologicalSpace.Opens (stokesDomain)

variable {U V : Opens (ℂˣ ⧸ Subgroup.zpowers q)} {z : ℂ}

@[simp] theorem val_mem_stokesDomain_iff {x : ℂˣ} :
    (x : ℂ) ∈ stokesDomain U ↔ QuotientGroup.mk x ∈ U := by
  simp only [stokesDomain, Set.mem_image, Set.mem_preimage, Units.val_inj, exists_eq_right,
    SetLike.mem_coe]

theorem _root_.TopologicalSpace.Opens.isOpen_stokesDomain
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :
    IsOpen (stokesDomain U) :=
  Units.isOpenEmbedding_val.isOpenMap _ (U.isOpen.preimage QuotientGroup.continuous_mk)

open TopologicalSpace.Opens (isOpen_stokesDomain)

/-- The lift of an open on the Stokes quotient to the complex plane. -/
@[expose] def _root_.TopologicalSpace.Opens.stokesDomainOpen
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) : Opens ℂ :=
  ⟨stokesDomain U, isOpen_stokesDomain U⟩

@[simp] theorem _root_.TopologicalSpace.Opens.coe_stokesDomainOpen :
    (U.stokesDomainOpen : Set ℂ) = stokesDomain U :=
  rfl

@[simp] theorem _root_.TopologicalSpace.Opens.mem_stokesDomainOpen :
    z ∈ U.stokesDomainOpen ↔ z ∈ stokesDomain U :=
  Iff.rfl

theorem stokesDomain_mono (h : U ≤ V) : stokesDomain U ⊆ stokesDomain V :=
  Set.image_mono (Set.preimage_mono h)

theorem _root_.TopologicalSpace.Opens.stokesDomainOpen_mono (h : U ≤ V) :
    U.stokesDomainOpen ≤ V.stokesDomainOpen :=
  fun _ hz ↦ Opens.mem_stokesDomainOpen.mpr (stokesDomain_mono h (Opens.mem_stokesDomainOpen.mp hz))

theorem ne_zero_of_mem_stokesDomain (hz : z ∈ stokesDomain U) : z ≠ 0 := by
  obtain ⟨x, _, rfl⟩ := hz
  exact x.ne_zero

theorem mem_stokesDomain_iff :
    z ∈ stokesDomain U ↔ ∃ h : z ≠ 0, QuotientGroup.mk (Units.mk0 z h) ∈ U :=
  ⟨fun hz ↦ ⟨ne_zero_of_mem_stokesDomain hz,
    (val_mem_stokesDomain_iff (x := Units.mk0 z (ne_zero_of_mem_stokesDomain hz))).mp hz⟩,
    fun ⟨h, hx⟩ ↦ ⟨Units.mk0 z h, hx, rfl⟩⟩

@[simp] theorem mul_mem_stokesDomain_iff : (q : ℂ) * z ∈ stokesDomain U ↔ z ∈ stokesDomain U := by
  by_cases hz : z = 0
  · rw [hz, mul_zero]
  let x := Units.mk0 z hz
  rw [← Units.val_mk0 hz, ← Units.val_mul]
  rw [val_mem_stokesDomain_iff, val_mem_stokesDomain_iff, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff q).mpr (Subgroup.mem_zpowers q),
    one_mul (QuotientGroup.mk (s := Subgroup.zpowers q) x)]

theorem mul_mem_stokesDomain (hz : z ∈ stokesDomain U) : (q : ℂ) * z ∈ stokesDomain U :=
  mul_mem_stokesDomain_iff.mpr hz

section OrderedSlopes

variable {α : Type*} [LinearOrder α]
/-- A holomorphic block upper-unitriangular gauge intertwining `A` and `B` on the lift of an open
of the multiplicative quotient `ℂˣ / q^ℤ`, extended by the identity outside the lift. -/
structure StokesGaugeSection (μ : ι → α) (A B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) where
  /-- Matrix on the punctured plane, extended by the identity. -/
  val : ℂ → Matrix ι ι ℂ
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

variable {μ : ι → α} {A A₁ A₂ A₃ B : ℂ → Matrix ι ι ℂ}
variable {U V W : Opens (ℂˣ ⧸ Subgroup.zpowers q)} {z : ℂ}

@[ext] theorem ext {G₁ G₂ : StokesGaugeSection μ A B U}
    (h : ∀ z ∈ stokesDomain U, G₁.val z = G₂.val z) : G₁ = G₂ := by
  have he := Set.EqOn.eq_of_one_off h G₁.outside G₂.outside; cases G₁; cases G₂; congr

/-- Extend a local holomorphic block upper-unitriangular intertwiner by `1` off the lifted open. -/
def ofLocal (G : ℂ → Matrix ι ι ℂ) (ht : ∀ z ∈ stokesDomain U, (G z).BlockUnitriangular μ)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ G z i j) (stokesDomain U))
    (hh : ∀ z ∈ stokesDomain U, G ((q : ℂ) * z) * A z = B z * G z) : StokesGaugeSection μ A B U :=
  ⟨(stokesDomain U).mulIndicator G, fun _ hz ↦ Set.mulIndicator_of_notMem hz _,
    fun _ hz ↦ by rw [Set.mulIndicator_of_mem hz]; exact ht _ hz,
    fun i j ↦ (ha i j).congr (isOpen_stokesDomain U) fun _ hz ↦ by rw [Set.mulIndicator_of_mem hz],
    fun _ hz ↦ by
      rw [Set.mulIndicator_of_mem hz, Set.mulIndicator_of_mem (mul_mem_stokesDomain hz), hh _ hz]⟩
@[simp] theorem val_ofLocal (G : ℂ → Matrix ι ι ℂ) (ht ha hh) (hz : z ∈ stokesDomain U) :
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
def id (A : ℂ → Matrix ι ι ℂ) (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) : StokesGaugeSection μ A A U :=
  ⟨fun _ ↦ 1, fun _ _ ↦ rfl, fun _ _ ↦ Matrix.blockUnitriangular_one,
    fun _ _ _ _ ↦ analyticAt_const, fun _ _ ↦ by simp⟩
@[simp] theorem val_id (A : ℂ → Matrix ι ι ℂ) (z : ℂ) :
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
        (G.horizontal z hz) (show (1 : Matrix ι ι ℂ) * B z = B z * 1 by simp)
        (G.triangular z hz).isUnit_det (G.triangular _ (mul_mem_stokesDomain hz)).isUnit_det⟩
@[simp] theorem val_inv (G : StokesGaugeSection μ A B U) (z : ℂ) : G.inv.val z = (G.val z)⁻¹ :=
  (rfl)
@[simp] theorem restrict_inv (h : V ≤ U) (G : StokesGaugeSection μ A B U) :
    G.inv.restrict h = (G.restrict h).inv :=
  ext fun _ hz ↦ by simp only [val_restrict h _ hz, val_inv]

@[simp] theorem comp_assoc {A₄ : ℂ → Matrix ι ι ℂ}
    (F : StokesGaugeSection μ A₃ A₄ U) (G : StokesGaugeSection μ A₂ A₃ U)
    (H : StokesGaugeSection μ A₁ A₂ U) : (F.comp G).comp H = F.comp (G.comp H) :=
  ext fun _ _ ↦ by simp only [val_comp, Matrix.mul_assoc]

@[simp] theorem id_comp (G : StokesGaugeSection μ A B U) : (id B U).comp G = G :=
  ext fun _ _ ↦ by simp

@[simp] theorem comp_id (G : StokesGaugeSection μ A B U) : G.comp (id A U) = G :=
  ext fun _ _ ↦ by simp

@[simp] theorem inv_comp_self (G : StokesGaugeSection μ A B U) : G.inv.comp G = id A U :=
  ext fun z hz ↦ by rw [val_comp, val_inv, val_id, Matrix.nonsing_inv_mul _
    (G.triangular z hz).isUnit_det]

@[simp] theorem comp_inv_self (G : StokesGaugeSection μ A B U) : G.comp G.inv = id B U :=
  ext fun z hz ↦ by rw [val_comp, val_inv, val_id, Matrix.mul_nonsing_inv _
    (G.triangular z hz).isUnit_det]

@[simp] theorem inv_comp_cancel_left (G : StokesGaugeSection μ A B U)
    (H : StokesGaugeSection μ A₁ A U) : G.inv.comp (G.comp H) = H := by
  rw [← comp_assoc, inv_comp_self, id_comp]

@[simp] theorem comp_inv_cancel_left (G : StokesGaugeSection μ A B U)
    (H : StokesGaugeSection μ A₁ B U) : G.comp (G.inv.comp H) = H := by
  rw [← comp_assoc, comp_inv_self, id_comp]

@[simp] theorem inv_inv (G : StokesGaugeSection μ A B U) : G.inv.inv = G :=
  ext fun z hz ↦ by rw [val_inv, val_inv, Matrix.nonsing_inv_nonsing_inv _
    (G.triangular z hz).isUnit_det]

@[simp] theorem comp_inv_rev (G : StokesGaugeSection μ A₂ A₃ U)
    (H : StokesGaugeSection μ A₁ A₂ U) : (G.comp H).inv = H.inv.comp G.inv :=
  ext fun _ _ ↦ by simp only [val_inv, val_comp, Matrix.mul_inv_rev]

end StokesGaugeSection

/-- A horizontal automorphism of the model on the lifted open. -/
abbrev StokesSection (μ : ι → α) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) := StokesGaugeSection μ B B U

namespace StokesSection

open StokesGaugeSection

variable {μ : ι → α} {B : ℂ → Matrix ι ι ℂ}

instance : One (StokesSection μ B U) := ⟨StokesGaugeSection.id B U⟩
instance : Mul (StokesSection μ B U) := ⟨StokesGaugeSection.comp⟩
instance : Inv (StokesSection μ B U) := ⟨StokesGaugeSection.inv⟩

theorem one_def : (1 : StokesSection μ B U) = StokesGaugeSection.id B U := (rfl)

theorem mul_def (S T : StokesSection μ B U) : S * T = S.comp T := (rfl)

theorem inv_def (S : StokesSection μ B U) : S⁻¹ = S.inv := (rfl)

@[simp] theorem val_one (z : ℂ) : (1 : StokesSection μ B U).val z = 1 := (rfl)
@[simp] theorem val_mul (S T : StokesSection μ B U) (z : ℂ) :
    (S * T).val z = S.val z * T.val z := (rfl)
@[simp] theorem val_inv (S : StokesSection μ B U) (z : ℂ) : (S⁻¹).val z = (S.val z)⁻¹ := (rfl)

instance : Group (StokesSection μ B U) where
  mul_assoc := StokesGaugeSection.comp_assoc
  one_mul := StokesGaugeSection.id_comp
  mul_one := StokesGaugeSection.comp_id
  inv_mul_cancel := StokesGaugeSection.inv_comp_self

/-- Restrict horizontal sections to a smaller open of the quotient. -/
def restrict (h : V ≤ U) : StokesSection μ B U →* StokesSection μ B V where
  toFun := StokesGaugeSection.restrict h
  map_one' := restrict_id h
  map_mul' := restrict_comp h

/-- Bundled restriction acts by restriction of local gauges. -/
@[simp] theorem restrict_apply (h : V ≤ U) (S : StokesSection μ B U) :
    restrict h S = StokesGaugeSection.restrict h S := (rfl)

@[simp] theorem _root_.TauCeti.StokesGaugeSection.restrict_one (h : V ≤ U) :
    StokesGaugeSection.restrict h (1 : StokesSection μ B U) = 1 :=
  StokesGaugeSection.restrict_id h

@[simp] theorem _root_.TauCeti.StokesGaugeSection.restrict_mul (h : V ≤ U)
    (S T : StokesSection μ B U) :
    StokesGaugeSection.restrict h (S * T) =
      StokesGaugeSection.restrict h S * StokesGaugeSection.restrict h T :=
  StokesGaugeSection.restrict_comp h S T

@[simp] theorem _root_.TauCeti.StokesGaugeSection.restrict_inv_stokesSection (h : V ≤ U)
    (S : StokesSection μ B U) :
    StokesGaugeSection.restrict h S⁻¹ = (StokesGaugeSection.restrict h S)⁻¹ :=
  StokesGaugeSection.restrict_inv h S

end StokesSection

/-- Presheaf of holomorphic horizontal block unitriangular matrices. The object part is
exposed so that restriction maps have source and target the groups of sections. -/
@[expose] def stokesPresheaf (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ) :
    TopCat.Presheaf GrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) where
  obj U := GrpCat.of (StokesSection μ B U.unop)
  map h := GrpCat.ofHom (StokesSection.restrict h.unop.le)
  map_id U := by
    apply GrpCat.ext
    intro S
    exact StokesGaugeSection.restrict_rfl S
  map_comp f g := by
    apply GrpCat.ext
    intro S
    exact (StokesGaugeSection.restrict_restrict f.unop.le g.unop.le S).symm

@[simp] theorem stokesPresheaf_obj (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesPresheaf q μ B).obj U = GrpCat.of (StokesSection μ B U.unop) := (rfl)

@[simp] theorem stokesPresheaf_map (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V) :
    (stokesPresheaf q μ B).map h =
      GrpCat.ofHom (StokesSection.restrict (μ := μ) (B := B) h.unop.le) := (rfl)

theorem stokesPresheaf_map_apply (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V)
    (S : StokesSection μ B U.unop) :
    (stokesPresheaf q μ B).map h S = StokesGaugeSection.restrict h.unop.le S := by
  rw [stokesPresheaf_map]
  exact (GrpCat.ofHom_apply _ _).trans (StokesSection.restrict_apply _ _)

@[simp] theorem mem_stokesDomain_iSup {κ : Type*} {W : κ → Opens (ℂˣ ⧸ Subgroup.zpowers q)} :
    z ∈ stokesDomain (iSup W) ↔ ∃ i, z ∈ stokesDomain (W i) := by
  simp only [stokesDomain, Opens.coe_iSup, Set.preimage_iUnion, Set.image_iUnion, Set.mem_iUnion]

@[simp] theorem mem_stokesDomain_inf :
    z ∈ stokesDomain (U ⊓ V) ↔ z ∈ stokesDomain U ∧ z ∈ stokesDomain V := by
  simp only [stokesDomain, Opens.coe_inf, Set.preimage_inter, Set.image_inter Units.val_injective,
    Set.mem_inter_iff]


@[simp] theorem stokesDomain_top (q : ℂˣ) :
    stokesDomain (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) = {0}ᶜ := by
  ext z; simp [mem_stokesDomain_iff]

section LocalValues

variable {F : Opens (ℂˣ ⧸ Subgroup.zpowers q) → Type*} {M : Type*}
  (val : ∀ {U}, F U → ℂ → M) (res : ∀ {U V}, V ≤ U → F U → F V)
  (hres : ∀ {U V} {z} (h : V ≤ U) (x : F U), z ∈ stokesDomain V →
    val (res h x) z = val x z)

include hres in
/-- Sections agreeing upon restriction agree pointwise on the lifted overlap. -/
theorem val_eq_val_of_restrict_eq_of_mem_stokesDomain {U V : Opens (ℂˣ ⧸ Subgroup.zpowers q)}
    {x : F U} {y : F V}
    (h : res (inf_le_left (b := V)) x = res inf_le_right y) {z}
    (hu : z ∈ stokesDomain U) (hv : z ∈ stokesDomain V) : val x z = val y z := by
  have hz := mem_stokesDomain_inf.mpr ⟨hu, hv⟩
  rw [← hres inf_le_left x hz, h, hres inf_le_right y hz]

end LocalValues

section GaugePresheaf

variable {m : Type u} [Fintype m] [DecidableEq m]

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
@[simp] theorem stokesGaugePresheaf_obj (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ)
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
  -- By definition the objects of the gauge presheaf are types of gauge sections.
  let S : ∀ i, StokesGaugeSection μ A B (W i) := sf
  have agree (i j : κ) (z : ℂ) (hi : z ∈ stokesDomain (W i)) (hj : z ∈ stokesDomain (W j)) :
      (S i).val z = (S j).val z := by
    have hz := mem_stokesDomain_inf.mpr ⟨hi, hj⟩
    have h : (S i).restrict inf_le_left = (S j).restrict inf_le_right :=
      (stokesGaugePresheaf_map_apply q μ A B ((W i).infLELeft (W j)).op (S i)).symm.trans <|
        (hc i j).trans (stokesGaugePresheaf_map_apply q μ A B ((W i).infLERight (W j)).op (S j))
    exact (val_restrict inf_le_left (S i) hz).symm.trans <|
      (congrArg (fun T ↦ T.val z) h).trans (val_restrict inf_le_right (S j) hz)
  let D := fun i ↦ stokesDomain (W i)
  let G := Set.iUnionLift D (fun i z ↦ (S i).val z) agree (⋃ i, D i) Set.Subset.rfl
  let F := Function.extend Subtype.val G (fun _ ↦ 1)
  have he i z (hz : z ∈ D i) : F z = (S i).val z :=
    (Subtype.val_injective.extend_apply G (fun _ ↦ 1) ⟨z, Set.mem_iUnion.mpr ⟨i, hz⟩⟩).trans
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
  have h : StokesGaugeSection.restrict (le_iSup W i) T = S i :=
    (stokesGaugePresheaf_map_apply q μ A B (Opens.leISup W i).op T).symm.trans (hT i)
  exact (val_restrict (le_iSup W i) T hi).symm.trans <|
    (congrArg (fun P ↦ P.val z) h).trans ((val_ofLocal F ht ha hh hz).trans (he i z hi)).symm

/-- The sheaf of local holomorphic block upper-unitriangular gauges from `A` to `B`.
Its definition exposes the section types and restriction maps used in
`stokesTorsorOfLocallyNonempty`.
-/
@[expose] def stokesGaugeSheaf (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ) :
    TopCat.Sheaf (Type u) (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesGaugePresheaf q μ A B, stokesGaugePresheaf_isSheaf q μ A B⟩

@[simp] theorem stokesGaugeSheaf_obj (q : ℂˣ) (μ : m → α) (A B : ℂ → Matrix m m ℂ) :
    (stokesGaugeSheaf q μ A B).obj = stokesGaugePresheaf q μ A B := (rfl)

end GaugePresheaf

/-- Horizontal holomorphic block unitriangular sections glue uniquely over open covers. -/
theorem stokesPresheaf_isSheaf (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ) :
    (stokesPresheaf q μ B).IsSheaf := by
  -- Forgetting the group structure gives the gauge presheaf for B to B definitionally:
  -- its sections are StokesGaugeSection μ B B and its maps are gauge restrictions.
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun κ W sf hc ↦ ?_
  exact (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).1
    (stokesGaugePresheaf_isSheaf q μ B B) W (fun i ↦ sf i) (fun i j ↦ hc i j)

/-- The group sheaf of holomorphic `B`-horizontal matrices on lifted opens, block
unitriangular with respect to `μ`. -/
def stokesSheaf (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ) :
    TopCat.Sheaf GrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesPresheaf q μ B, stokesPresheaf_isSheaf q μ B⟩

@[simp] theorem stokesSheaf_obj (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ) :
    (stokesSheaf q μ B).obj = stokesPresheaf q μ B := (rfl)

/-- Multiplicative equivalence identifying sections of `stokesSheaf q μ B` with
`StokesSection μ B U.unop` without unfolding `stokesSheaf`. -/
def stokesSheafObjMulEquiv (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesSheaf q μ B).obj.obj U ≃* StokesSection μ B U.unop :=
  MulEquiv.refl (StokesSection μ B U.unop)

/-- Restricting sheaf sections corresponds to restricting their Stokes sections. -/
@[simp] theorem stokesSheafObjMulEquiv_map (q : ℂˣ) (μ : ι → α) (B : ℂ → Matrix ι ι ℂ)
    {U V} (h : U ⟶ V) (S : (stokesSheaf q μ B).obj.obj U) :
    stokesSheafObjMulEquiv q μ B V ((stokesSheaf q μ B).obj.map h S) =
      StokesGaugeSection.restrict h.unop.le (stokesSheafObjMulEquiv q μ B U S) :=
  stokesPresheaf_map_apply q μ B h S

end OrderedSlopes

/-- Complement of the forbidden class `[-c]` in the multiplicative quotient. -/
def stokesOpen (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ) : Opens (ℂˣ ⧸ Subgroup.zpowers q) where
  carrier := {x | x ≠ QuotientGroup.mk (-c)}
  is_open' := by
    let : Fact (‖(q : ℂ)‖ < 1) := ⟨hq⟩
    exact isOpen_ne

@[simp] theorem mem_stokesOpen (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ)
    {x : ℂˣ ⧸ Subgroup.zpowers q} : x ∈ stokesOpen hq c ↔ x ≠ QuotientGroup.mk (-c) :=
  Iff.rfl

@[simp] theorem stokesDomain_stokesOpen (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ) :
    stokesDomain (stokesOpen hq c) = admissibleDomain (q : ℂ) (c : ℂ) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (val_mem_admissibleDomain_iff_mk_ne_mk_neg hq).mpr hx
  · intro hz
    let x := Units.mk0 z ((mem_admissibleDomain_iff _ _ _).mp hz).1
    exact ⟨x, (val_mem_admissibleDomain_iff_mk_ne_mk_neg (z := x) (c := c) hq).mp hz, rfl⟩

variable {μ : ι → ℤ} {A B : ℂ → Matrix ι ι ℂ} {hq : ‖(q : ℂ)‖ < 1}

open StokesGaugeSection

namespace StokesSection

variable {c d e : ℂˣ} (F : StokesGauge q μ A B c) (G : StokesGauge q μ A B d)
    (H : StokesGauge q μ A B e)

private lemma gauge_on_open (hc : U ≤ stokesOpen hq c) (hz : z ∈ stokesDomain U) :
    z ∈ admissibleDomain (q : ℂ) (c : ℂ) ∧ (F.val z).det ≠ 0 := by
  have hm := stokesDomain_mono hc hz
  rw [stokesDomain_stokesOpen] at hm
  exact ⟨hm, (F.bound.blockUnitriangular hm).isUnit_det.ne_zero⟩

/-- Transition section on any open contained in the overlap of two direction opens. -/
def transition (F : StokesGauge q μ A B c) (G : StokesGauge q μ A B d)
    (hc : U ≤ stokesOpen hq c) (hd : U ≤ stokesOpen hq d) : StokesSection μ B U :=
  have hm : stokesDomain U ⊆ admissibleDomain (q : ℂ) (c : ℂ) ∩
      admissibleDomain (q : ℂ) (d : ℂ) := by
    exact fun _ hz ↦ ⟨(gauge_on_open F hc hz).1, (gauge_on_open G hd hz).1⟩
  ofLocal (stokesTransition F.val G.val)
    (fun _ hz ↦ F.bound.blockUnitriangular_stokesTransition G.bound (hm hz))
    (fun i j ↦ (F.bound.analyticOnNhd_stokesTransition hq G.bound i j).mono hm)
    (fun z hz ↦ F.bound.stokesTransition_mul_eq_mul_stokesTransition (hm hz).1
      (F.intertwines z (hm hz).1) (G.intertwines z (hm hz).2))

@[simp] theorem val_transition (hc : U ≤ stokesOpen hq c) (hd : U ≤ stokesOpen hq d)
    (hz : z ∈ stokesDomain U) :
    (transition F G hc hd).val z = stokesTransition F.val G.val z := by
  simp only [transition, val_ofLocal _ _ _ _ hz]

@[simp] theorem transition_self (hc : U ≤ stokesOpen hq c) :
    transition F F hc hc = 1 := by
  apply ext
  intro z hz
  rw [val_transition _ _ _ _ hz, val_one]
  exact stokesTransition_self (gauge_on_open F hc hz).2

@[simp] theorem transition_inv (hc : U ≤ stokesOpen hq c) (hd : U ≤ stokesOpen hq d) :
    (transition F G hc hd)⁻¹ = transition G F hd hc := by
  apply ext
  intro z hz
  rw [val_inv, val_transition _ _ _ _ hz, val_transition _ _ _ _ hz]
  exact stokesTransition_inv (gauge_on_open F hc hz).2 _

@[simp] theorem restrict_transition (hc : U ≤ stokesOpen hq c) (hd : U ≤ stokesOpen hq d)
    (h : V ≤ U) :
    StokesGaugeSection.restrict h (transition F G hc hd) =
      transition F G (h.trans hc) (h.trans hd) := by
  apply ext
  intro z hz
  rw [StokesGaugeSection.val_restrict h _ hz, val_transition _ _ _ _ (stokesDomain_mono h hz),
    val_transition _ _ _ _ hz]

/-- On any triple overlap the transition sections satisfy the nonabelian cocycle law. -/
@[simp] theorem transition_cocycle (hc : U ≤ stokesOpen hq c) (hd : U ≤ stokesOpen hq d)
    (he : U ≤ stokesOpen hq e) :
    transition F G hc hd * transition G H hd he = transition F H hc he := by
  apply ext
  intro z hz
  rw [val_mul, val_transition _ _ _ _ hz, val_transition _ _ _ _ hz, val_transition _ _ _ _ hz]
  exact stokesTransition_mul_stokesTransition (gauge_on_open G hd hz).2
    F.val H.val

/-- Changing each gauge by a horizontal automorphism changes the transition by the
corresponding nonabelian coboundary on the overlap. -/
theorem transition_eq_inv_mul_transition_mul
    (F' : StokesGauge q μ A B c) (G' : StokesGauge q μ A B d)
    (hc : U ≤ stokesOpen hq c) (hd : U ≤ stokesOpen hq d) (P T : StokesSection μ B U)
    (hf : ∀ z ∈ stokesDomain U, F'.val z = F.val z * P.val z)
    (hg : ∀ z ∈ stokesDomain U, G'.val z = G.val z * T.val z) :
    transition F' G' hc hd = P⁻¹ * transition F G hc hd * T := by
  apply ext
  intro z hz
  simp only [val_transition _ _ _ _ hz, val_mul, val_inv]
  simpa only [stokesTransition_apply, hf z hz, hg z hz] using
    stokesTransition_mul_right F.val G.val P.val T.val z

end StokesSection

section IntegralModel

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {r : κ → Type*}
  [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]

/-- For the integral model the shifted `(i,j)` block equals
`z^(μ j - μ i) • (Cᵢ * Sᵢⱼ(z) * Cⱼ⁻¹)`. -/
theorem StokesSection.submatrix_val_mul_eq_zpow_smul (μ : κ → ℤ) (C : ∀ i, GL (r i) ℂ)
    (S : StokesSection (fun a : Σ i, r i ↦ μ a.1)
      (fun z ↦ blockDiagonal' fun i ↦ z ^ (-μ i) • (C i).val) U)
    (hz : z ∈ stokesDomain U) (i j : κ) :
    (S.val ((q : ℂ) * z)).submatrix (Sigma.mk i) (Sigma.mk j) =
      z ^ (μ j - μ i) •
        ((C i).val * (S.val z).submatrix (Sigma.mk i) (Sigma.mk j) * ((C j)⁻¹).val) := by
  have hz0 := ne_zero_of_mem_stokesDomain hz
  have h := congrArg (fun M ↦ M.submatrix (Sigma.mk i) (Sigma.mk j)) (S.horizontal z hz)
  rw [submatrix_mul_blockDiagonal', submatrix_blockDiagonal'_mul,
    Matrix.mul_smul, Matrix.smul_mul] at h
  have hc := congrArg (fun M ↦ z ^ μ j • (M * ((C j)⁻¹).val)) h
  simpa only [Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, smul_smul,
    ← zpow_add₀ hz0, add_neg_cancel, zpow_zero, one_smul, sub_eq_add_neg] using hc

end IntegralModel

end TauCeti
