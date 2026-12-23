/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Lattice
import TauCeti.Algebra.Algebra.Operations
import TauCeti.NumberTheory.ComplexMultiplication.LatticeClass
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Basic
import TauCeti.Data.ZMod.Cyclic
import TauCeti.RingTheory.FractionalIdeal.Projective
import TauCeti.RingTheory.Localization.Submodule
import TauCeti.RingTheory.PicardGroup.Quotient
import Mathlib.Algebra.Order.Monoid.Unbundled.Units

/-!
# Cyclic level structures on CM ideal lattices

Fix an embedding `σ : K →+* ℂ` and period pairs for two fractional ideals `I = 𝔫 J` and `J`
of an order `O`. The identity on ℂ induces an `O`-equivariant analytic isogeny from the
curve of `I` to the curve of `J`. For an invertible level ideal `𝔫` this is the pair
`ℂ / σ(I) → ℂ / σ(𝔫⁻¹ I)` used to construct Heegner points on `X₀(N)`.

The kernel on complex Weierstrass points is canonically parametrized by `J / 𝔫 J`.
When `J` is invertible, reduction of an invertible module over the finite ring `O / 𝔫`
identifies the kernel noncanonically with `O / 𝔫`. Thus the level condition tests the
additive structure of the residue ring, even at nonsquarefree levels.
`isAddCyclic_ker_idealPointHom_and_natCard_eq_iff` gives the criterion in both directions and
`exists_idealPointHom_ker_eq_zmultiples` realizes the pair for every invertible source ideal.
The annihilator of the subgroup recovers the level ideal, which distinguishes the two
orientations at a split prime.

## References

* B. H. Gross, *Heegner points on X₀(N)*, in *Modular forms (Durham, 1983)*, Ellis Horwood,
  1984, §§I.1–I.2.
-/

public noncomputable section

open FractionalIdeal

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
  {σ : K →+* ℂ} {I J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}
  {𝔫 : Ideal O.toSubalgebra} {L M : PeriodPair}
  (hL : (L.lattice : Set ℂ) = σ '' I) (hM : (M.lattice : Set ℂ) = σ '' J)
  (hIJ : I = ↑𝔫 * J)

/-- The analytic ideal isogeny on complex points for `I = 𝔫 J`, induced by the identity
on the common universal cover. -/
def idealPointHom : L.weierstrassCurve.toAffine.Point →+ M.weierstrassCurve.toAffine.Point :=
  PeriodPair.scalarPointHom 1 fun _ hz ↦ by
    simpa using lattice_le_of_le hL hM (hIJ.le.trans (mul_le_of_le_one_left' coeIdeal_le_one)) hz

/-- The analytic ideal isogeny is the scalar map with scalar one. -/
theorem idealPointHom_def :
    idealPointHom hL hM hIJ = PeriodPair.scalarPointHom 1
      (fun _ hz ↦ by
        simpa using lattice_le_of_le hL hM
          (hIJ.le.trans (mul_le_of_le_one_left' coeIdeal_le_one)) hz) :=
  (rfl)

/-- The ideal isogeny preserves the uniformizing parameter. -/
@[simp]
theorem idealPointHom_weierstrassPoint (z : ℂ) :
    idealPointHom hL hM hIJ (L.weierstrassPoint z) = M.weierstrassPoint z := by
  simp [idealPointHom]

/-- The ideal isogeny is surjective on complex points. -/
theorem idealPointHom_surjective : Function.Surjective (idealPointHom hL hM hIJ) := by
  rw [idealPointHom]
  exact PeriodPair.scalarPointHom_surjective one_ne_zero _

/-- At level one, taking the same periods at both ends gives the identity. -/
@[simp]
theorem idealPointHom_top :
    idealPointHom hL hL (𝔫 := ⊤) (by rw [coeIdeal_top, one_mul]) = AddMonoidHom.id _ := by
  rw [idealPointHom, PeriodPair.scalarPointHom_one]

/-- The ideal isogeny intertwines the two actions of the order. -/
@[simp]
theorem idealPointHom_orderEndRingHom (a : O.toSubalgebra)
    (P : L.weierstrassCurve.toAffine.Point) :
    idealPointHom hL hM hIJ (orderEndRingHom hL a P) =
      orderEndRingHom hM a (idealPointHom hL hM hIJ P) := by
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  simp

/-- A point is in the kernel exactly when its parameter comes from the target ideal. -/
theorem weierstrassPoint_mem_ker_idealPointHom_iff (z : ℂ) :
    L.weierstrassPoint z ∈ (idealPointHom hL hM hIJ).ker ↔ z ∈ σ '' J := by
  rw [AddMonoidHom.mem_ker, idealPointHom_weierstrassPoint,
    PeriodPair.weierstrassPoint_eq_zero_iff, ← SetLike.mem_coe, hM]

/-- Parametrize the kernel before quotienting by the source ideal. -/
private def kerParam : J →+ (idealPointHom hL hM hIJ).ker :=
  (L.weierstrassPointHom.comp (σ.toAddMonoidHom.comp
    J.coeToSubmodule.subtype.toAddMonoidHom)).codRestrict _ fun x ↦ by
      simp only [AddMonoidHom.comp_apply, PeriodPair.weierstrassPointHom_apply,
        weierstrassPoint_mem_ker_idealPointHom_iff]
      exact ⟨x, x.property, rfl⟩

private theorem coe_kerParam (x : J) :
    (kerParam hL hM hIJ x : L.weierstrassCurve.toAffine.Point) =
      L.weierstrassPoint (σ x) := by
  simp [kerParam]

private theorem kerParam_surjective : Function.Surjective (kerParam hL hM hIJ) := by
  rintro ⟨P, hP⟩
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  obtain ⟨x, hx, rfl⟩ := (weierstrassPoint_mem_ker_idealPointHom_iff hL hM hIJ z).mp hP
  exact ⟨⟨x, hx⟩, Subtype.ext (coe_kerParam hL hM hIJ _)⟩

private theorem ker_kerParam :
    (kerParam hL hM hIJ).ker = (𝔫 • (⊤ : Submodule O.toSubalgebra J)).toAddSubgroup := by
  ext x
  have hsub : I.coeToSubmodule = 𝔫 • J.coeToSubmodule := by
    rw [hIJ, coeToSubmodule_mul, coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule_mul_eq_smul]
  simp only [AddMonoidHom.mem_ker, Subtype.ext_iff, coe_kerParam, ZeroMemClass.coe_zero,
    PeriodPair.weierstrassPoint_eq_zero_iff, Submodule.mem_toAddSubgroup,
    Submodule.mem_smul_top_iff, ← hsub, mem_coeToSubmodule]
  rw [← SetLike.mem_coe, hL, σ.injective.mem_set_image, SetLike.mem_coe]

/-- The canonical parametrization of the kernel by the target ideal modulo the source ideal. -/
def idealPointHomKerEquiv :
    (J ⧸ 𝔫 • (⊤ : Submodule O.toSubalgebra J)) ≃+ (idealPointHom hL hM hIJ).ker :=
  QuotientAddGroup.liftEquiv _ (kerParam_surjective hL hM hIJ) (ker_kerParam hL hM hIJ).symm

/-- The class of `x` parametrizes the point with uniformizing parameter `σ x`. -/
@[simp]
theorem coe_idealPointHomKerEquiv_mk (x : J) :
    (idealPointHomKerEquiv hL hM hIJ (Submodule.Quotient.mk x) :
      L.weierstrassCurve.toAffine.Point) = L.weierstrassPoint (σ x) := by
  rw [← Submodule.Quotient.quotientAddGroupMk_eq_mk]
  exact (congrArg Subtype.val (QuotientAddGroup.liftEquiv_mk _
    (kerParam_surjective hL hM hIJ) (ker_kerParam hL hM hIJ).symm x)).trans
      (coe_kerParam hL hM hIJ x)

/-- Multiplication on the ideal quotient gives the action of the order on kernel points.
Use this explicitly to pass from module scalars to the endomorphism presentation. -/
theorem coe_idealPointHomKerEquiv_smul (a : O.toSubalgebra)
    (x : J ⧸ 𝔫 • (⊤ : Submodule O.toSubalgebra J)) :
    (idealPointHomKerEquiv hL hM hIJ (a • x) : L.weierstrassCurve.toAffine.Point) =
      orderEndRingHom hL a (idealPointHomKerEquiv hL hM hIJ x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    simp only [← Submodule.Quotient.mk_smul, coe_idealPointHomKerEquiv_mk,
      orderEndRingHom_weierstrassPoint, Submodule.coe_smul, Subalgebra.smul_def, smul_eq_mul,
      map_mul]

include hL hIJ in
private theorem level_ne_bot : 𝔫 ≠ ⊥ := by
  intro h
  have hω : L.ω₁ ∈ σ '' I := hL ▸ L.ω₁_mem_lattice
  obtain ⟨y, hy, he⟩ := hω
  rw [SetLike.mem_coe, hIJ, h, coeIdeal_bot, zero_mul, mem_zero_iff] at hy
  exact L.ω₁_ne_zero (by rw [← he, hy, map_zero])

include hL hIJ in
private theorem finite_quotient_level : Finite (O.toSubalgebra ⧸ 𝔫) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (level_ne_bot hL hIJ)

/-- For an invertible target ideal, the kernel is a free rank-one module over the residue
ring. The choice of generator is not canonical. -/
theorem exists_quotient_addEquiv_ker_idealPointHom (hJ : IsUnit J) :
    ∃ e : (O.toSubalgebra ⧸ 𝔫) ≃+ (idealPointHom hL hM hIJ).ker,
      ∀ (a : O.toSubalgebra) (x : O.toSubalgebra ⧸ 𝔫),
        (e (a • x) : L.weierstrassCurve.toAffine.Point) = orderEndRingHom hL a (e x) := by
  have := finite_quotient_level hL hIJ
  obtain ⟨J, rfl⟩ := hJ
  obtain ⟨e⟩ := Module.Invertible.nonempty_quotientEquiv J.val 𝔫
  refine ⟨e.symm.toAddEquiv.trans (idealPointHomKerEquiv hL hM hIJ), fun a x ↦ ?_⟩
  simp only [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
    map_smul e.symm, coe_idealPointHomKerEquiv_smul]

/-- The analytic degree of the ideal isogeny is the index of the level ideal. -/
theorem natCard_ker_idealPointHom (hJ : IsUnit J) :
    Nat.card (idealPointHom hL hM hIJ).ker = Nat.card (O.toSubalgebra ⧸ 𝔫) := by
  obtain ⟨e, -⟩ := exists_quotient_addEquiv_ker_idealPointHom hL hM hIJ hJ
  exact Nat.card_congr e.symm.toEquiv

/-- **Cyclic level criterion.** The isogeny has cyclic kernel of order `N` exactly when the
residue ring of the level ideal is isomorphic to `ℤ/N`. -/
theorem isAddCyclic_ker_idealPointHom_and_natCard_eq_iff (hJ : IsUnit J) (N : ℕ) :
    IsAddCyclic (idealPointHom hL hM hIJ).ker ∧ Nat.card (idealPointHom hL hM hIJ).ker = N ↔
      Nonempty (O.toSubalgebra ⧸ 𝔫 ≃+* ZMod N) := by
  obtain ⟨e, -⟩ := exists_quotient_addEquiv_ker_idealPointHom hL hM hIJ hJ
  rw [← e.isAddCyclic, natCard_ker_idealPointHom hL hM hIJ hJ]
  have := finite_quotient_level hL hIJ
  exact isAddCyclic_and_natCard_eq_iff_nonempty_ringEquiv_zmod _ N

/-! ### Recovering the level from the subgroup -/

/-- The order elements annihilating the kernel recover the level ideal, so distinct oriented
level ideals with invertible targets give distinct subgroups on the same source. -/
theorem forall_mem_ker_idealPointHom_orderEndRingHom_eq_zero_iff
    (hJ : IsUnit J) (a : O.toSubalgebra) :
    (∀ P ∈ (idealPointHom hL hM hIJ).ker, orderEndRingHom hL a P = 0) ↔ a ∈ 𝔫 := by
  obtain ⟨e, he⟩ := exists_quotient_addEquiv_ker_idealPointHom hL hM hIJ hJ
  have ha : a ∈ 𝔫 ↔ ∀ x : O.toSubalgebra ⧸ 𝔫, a • x = 0 := by
    rw [← Module.mem_annihilator, Ideal.annihilator_quotient]
  rw [ha]
  constructor
  · intro h x
    apply e.map_eq_zero_iff.mp
    exact Subtype.ext ((he a x).trans (h _ (e x).property))
  · intro h P hP
    obtain ⟨x, hx⟩ := e.surjective ⟨P, hP⟩
    simpa only [hx, h x, e.map_zero, ZeroMemClass.coe_zero] using (he a x).symm

include hL hIJ in
/-- Cancel the invertible level ideal to test membership in the target ideal using the
source lattice. -/
private theorem mem_iff_forall_mul_mem_lattice
    (hn : IsUnit (𝔫 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)) (x : K) :
    x ∈ J ↔ ∀ a ∈ 𝔫, σ a * σ x ∈ L.lattice := by
  calc
    x ∈ J ↔ spanSingleton _ x * ↑𝔫 ≤ I := by
      rw [hIJ, mul_comm _ J, hn.mul_le_mul_right, spanSingleton_le_iff_mem]
    _ ↔ ∀ t ∈ (𝔫 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K), x * t ∈ I :=
      spanSingleton_mul_le_iff
    _ ↔ ∀ a ∈ 𝔫, σ a * σ x ∈ L.lattice := by
      have hmem (y : K) : σ y ∈ L.lattice ↔ y ∈ I := by
        rw [← SetLike.mem_coe, hL, σ.injective.mem_set_image, SetLike.mem_coe]
      simp [mem_coeIdeal, ← map_mul, hmem, mul_comm x]

/-- For invertible `𝔫`, the kernel is exactly the full `𝔫`-torsion of the source curve. -/
theorem mem_ker_idealPointHom_iff
    (hn : IsUnit (𝔫 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    (P : L.weierstrassCurve.toAffine.Point) :
    P ∈ (idealPointHom hL hM hIJ).ker ↔ ∀ a ∈ 𝔫, orderEndRingHom hL a P = 0 := by
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [weierstrassPoint_mem_ker_idealPointHom_iff]
  simp only [orderEndRingHom_weierstrassPoint, PeriodPair.weierstrassPoint_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_iff_forall_mul_mem_lattice hL hIJ hn x).mp hx
  · intro h
    -- A nonzero element of the level ideal brings the parameter into the embedded field.
    obtain ⟨a, ha, ha0⟩ := 𝔫.ne_bot_iff.mp (level_ne_bot hL hIJ)
    have hay : σ a * z ∈ σ '' I := hL ▸ h a ha
    obtain ⟨y, -, hy⟩ := hay
    have ha' : σ a ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (by simpa using ha0)
    have hz : σ (y / a) = z := by rw [map_div₀, hy, mul_div_cancel_left₀ _ ha']
    refine ⟨y / a, (mem_iff_forall_mul_mem_lattice hL hIJ hn _).mpr ?_, hz⟩
    rwa [hz]

/-- **The analytic Heegner pair.** For any invertible source `I` and invertible level ideal
`𝔫` with residue ring `ℤ/N`, realize the two lattices of `I → 𝔫⁻¹ I` and a generator of
exact order `N` for the isogeny kernel. This includes `N = 1`. -/
theorem exists_idealPointHom_ker_eq_zmultiples (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ NumberField.ComplexEmbedding.IsReal σ) (hI : IsUnit I)
    (hn : IsUnit (𝔫 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    {N : ℕ} (e : O.toSubalgebra ⧸ 𝔫 ≃+* ZMod N) :
    ∃ (J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) (L M : PeriodPair)
      (hL : (L.lattice : Set ℂ) = σ '' I)
      (hM : (M.lattice : Set ℂ) = σ '' J)
      (hIJ : I = ↑𝔫 * J) (P : L.weierstrassCurve.toAffine.Point),
      addOrderOf P = N ∧ (idealPointHom hL hM hIJ).ker = AddSubgroup.zmultiples P := by
  have hJ := (hn.unit⁻¹).isUnit.mul hI
  obtain ⟨L, hL⟩ := exists_periodPair_lattice_eq hK hσ hI.ne_zero
  obtain ⟨M, hM⟩ := exists_periodPair_lattice_eq hK hσ hJ.ne_zero
  have hIJ : I = ↑𝔫 * (↑hn.unit⁻¹ * I) := (hn.unit.mul_inv_cancel_left I).symm
  obtain ⟨hc, hcard⟩ :=
    (isAddCyclic_ker_idealPointHom_and_natCard_eq_iff hL hM hIJ hJ N).mpr ⟨e⟩
  obtain ⟨P, hP⟩ := AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _ |>.mp hc
  rw [← hP, Nat.card_zmultiples] at hcard
  exact ⟨_, L, M, hL, hM, hIJ, P, hcard, hP.symm⟩

/-- **The isogeny of an integral ideal has degree its norm.** Let `Λ` be a lattice with
multiplier ring `σ(O)` and `𝔫` an ideal of `O` with lattice `σ(𝔫)`. The identity of `ℂ` induces a
map `ℂ / σ(𝔫) Λ → ℂ / Λ` of the complex points of the Weierstrass curves (see
`TauCeti.GlobalNumberFields.NumberFieldOrder.lattice_mul_le_lattice` for its existence), whose
kernel has `#(O / 𝔫)` points. -/
theorem natCard_ker_scalarPointHom_one_of_lattice_eq_mul
    {𝔫 : Ideal O.toSubalgebra} {A L L' : PeriodPair}
    (hA : (A.lattice : Set ℂ) = σ '' (𝔫 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom)
    (hL' : L'.lattice = A.lattice * L.lattice) (h : ∀ z ∈ L'.lattice, 1 * z ∈ L.lattice) :
    Nat.card (PeriodPair.scalarPointHom 1 h).ker = Nat.card (O.toSubalgebra ⧸ 𝔫) := by
  have hK := finrank_eq_two_of_coe_lattice_eq hA
  have hσ := not_isReal_of_coe_lattice_eq hA
  -- Up to the factor `c`, `Λ` is the lattice `σ(J)` of an invertible ideal `J`.
  obtain ⟨J, hJp, c, hJ⟩ := exists_isProper_lattice_smul_eq hσ hL
  have hJu : IsUnit J := (O.isProperFractionalIdeal_iff_isUnit_of_finrank_eq_two hK J).mp hJp
  obtain ⟨P, hP⟩ := exists_periodPair_lattice_eq hK hσ
    (mul_ne_zero (ne_zero_of_coe_lattice_eq hA) hJu.ne_zero)
  -- Then `c σ(𝔫) Λ = σ(𝔫 J)`, and the map is the ideal isogeny of `𝔫 J ⊆ J`, rescaled by `c`.
  have hcL' : (c • L').lattice = P.lattice := SetLike.coe_injective <| by
    rw [hP, ← coe_lattice_mul_eq_image_mul hA hJ, PeriodPair.lattice_smul, hL',
      PeriodPair.lattice_smul, Submodule.mul_map_mulLeft]
  have h₁ : ∀ z ∈ P.lattice, 1 * z ∈ (c • L).lattice := fun z hz ↦ by
    rw [← hcL', PeriodPair.mem_lattice_smul_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [one_mul, PeriodPair.mul_mem_lattice_smul_iff]
    simpa using h w hw
  have he : idealPointHom hP hJ rfl = PeriodPair.scalarPointHom 1 h₁ :=
    PeriodPair.pointHom_ext _ fun z ↦ by simp
  -- The scalar `1` is read as the unit `1 : ℂˣ` in `PeriodPair.natCard_ker_scalarPointHom`.
  calc Nat.card (PeriodPair.scalarPointHom 1 h).ker
      = L'.lattice.toAddSubgroup.relIndex L.lattice.toAddSubgroup :=
        (PeriodPair.natCard_ker_scalarPointHom 1 h).trans (by rw [one_smul])
    _ = P.lattice.toAddSubgroup.relIndex (c • L).lattice.toAddSubgroup := by
        rw [← hcL', PeriodPair.relIndex_lattice_smul_lattice_smul]
    _ = Nat.card (PeriodPair.scalarPointHom 1 h₁).ker :=
        ((PeriodPair.natCard_ker_scalarPointHom 1 h₁).trans (by rw [one_smul])).symm
    _ = Nat.card (O.toSubalgebra ⧸ 𝔫) := by
        rw [← he]
        exact natCard_ker_idealPointHom hP hJ rfl hJu

end TauCeti.GlobalNumberFields.NumberFieldOrder
