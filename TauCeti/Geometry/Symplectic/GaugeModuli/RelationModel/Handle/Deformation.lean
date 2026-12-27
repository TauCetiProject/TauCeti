/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Handle.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Deformation

/-!
# Infinitesimal restriction across a one-handle

In a one-handle normal form the incoming holonomies `x` extend to the outgoing tuple
`Fin.snoc x (C, 1)`. A deformation of the handle consists of a cocycle at `x` and an arbitrary
variation of `C`; the variation of the last holonomy is zero. Quotienting these deformations by
infinitesimal simultaneous conjugation gives the first deformation cohomology of the handle.

Restriction to the outgoing surface is injective on this cohomology. For a primitive twist its
dimension is `(2g - 1)(r² - 1)`. For every twist, even at reducible tuples, it is half the sum of
the dimensions of the first deformation cohomologies of the two ends, because the infinitesimal
stabilizer of the handle is that of the outgoing tuple. These are linear statements about the
holonomy model; they provide the deformation calculation for the elementary correspondence,
without asserting a smooth or symplectic structure on the orbit space.

## References

* K. Wehrheim and C. T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, Lemmas 3.4.4 and 3.4.5.
-/

public section

noncomputable section

open Matrix Module

namespace TauCeti

variable {r g : ℕ}

open SpecialUnitaryDeformation

namespace GaugeModuli

variable {ζ : ℂ}

/-- A handle cocycle is an incoming surface cocycle together with a free core variation. -/
abbrev HandleCocycles (x : relationSet r ζ g) :=
  surfaceCocycles x × specialUnitaryLieAlgebra (Fin r)

/-- Restriction of a handle cocycle to the outgoing surface appends `(v, 0)`. -/
noncomputable def handleOutgoingCocycles (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    HandleCocycles x →ₗ[ℝ] surfaceCocycles (handleExtend r ζ g (x, C)) where
  toFun w := ⟨Fin.snoc w.1.val (w.2, 0), by
    rw [LinearMap.mem_ker, coe_handleExtend_apply,
      commutatorProductLinearizationSpecialUnitary_snoc_one]
    exact w.1.property⟩
  map_add' w z := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' a w := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

@[simp]
theorem coe_handleOutgoingCocycles_apply (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (w : HandleCocycles x) :
    (handleOutgoingCocycles x C w).val = Fin.snoc w.1.val (w.2, 0) := (rfl)

/-- Restriction to the outgoing surface loses no handle cocycle coordinates. -/
theorem handleOutgoingCocycles_injective (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) : Function.Injective (handleOutgoingCocycles x C) := by
  intro w z h
  have h' := congrArg Subtype.val h
  simp only [coe_handleOutgoingCocycles_apply] at h'
  obtain ⟨h₁, h₂⟩ := Fin.snoc_injective2 h'
  exact Prod.ext (Subtype.ext h₁) (congrArg Prod.fst h₂)

/-- A cocycle at the outgoing surface extends over the handle exactly when its variation of the
last, contractible holonomy vanishes. -/
theorem range_handleOutgoingCocycles (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    LinearMap.range (handleOutgoingCocycles x C) =
      LinearMap.ker ((LinearMap.snd ℝ _ _).comp ((LinearMap.proj (Fin.last g)).comp
        (surfaceCocycles (handleExtend r ζ g (x, C))).subtype)) := by
  ext w
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  constructor
  · rintro ⟨v, rfl⟩
    simp
  · intro hw
    have hlast : w.val (Fin.last g) = ((w.val (Fin.last g)).1, 0) := Prod.ext rfl hw
    have hs : Fin.snoc (Fin.init w.val) ((w.val (Fin.last g)).1, 0) = w.val := by
      rw [← hlast, Fin.snoc_init_self]
    have hi : Fin.init w.val ∈
        LinearMap.ker (commutatorProductLinearizationSpecialUnitary x.val) := by
      rw [LinearMap.mem_ker,
        ← commutatorProductLinearizationSpecialUnitary_snoc_one x.val C (Fin.init w.val)
          (w.val (Fin.last g)).1, hs]
      have hw' := w.property
      rw [LinearMap.mem_ker, coe_handleExtend_apply] at hw'
      exact hw'
    exact ⟨(⟨Fin.init w.val, hi⟩, (w.val (Fin.last g)).1), Subtype.ext hs⟩

/-- Infinitesimal conjugation on the handle: conjugate the incoming tuple and the core holonomy. -/
noncomputable def handleCoboundary (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    specialUnitaryLieAlgebra (Fin r) →ₗ[ℝ] HandleCocycles x :=
  (surfaceCoboundary x).prod
    ((LinearMap.proj (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup C⁻¹)).comp
      (specialUnitaryAdjointRepresentation (Fin r)).coboundary)

@[simp]
theorem handleCoboundary_fst (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (handleCoboundary x C Y).1 = surfaceCoboundary x Y := (rfl)

/-- The core coordinate is infinitesimal conjugation at the new holonomy. -/
@[simp]
theorem coe_handleCoboundary_snd_apply (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) (Y : specialUnitaryLieAlgebra (Fin r)) :
    ((handleCoboundary x C Y).2 : Matrix (Fin r) (Fin r) ℂ) =
      star (C : Matrix (Fin r) (Fin r) ℂ) * Y * C - Y := by
  simp [handleCoboundary, ← Matrix.star_eq_inv]

/-- Restriction commutes with infinitesimal conjugation. -/
@[simp]
theorem handleOutgoingCocycles_handleCoboundary (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) (Y : specialUnitaryLieAlgebra (Fin r)) :
    handleOutgoingCocycles x C (handleCoboundary x C Y) =
      surfaceCoboundary (handleExtend r ζ g (x, C)) Y := by
  apply Subtype.ext
  simp only [coe_handleOutgoingCocycles_apply, handleCoboundary_fst, coe_surfaceCoboundary_apply,
    coe_handleExtend_apply, commutatorProductCoboundary_snoc]
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;> simp [← Matrix.star_eq_inv]

/-- First deformation cohomology of the one-handle holonomy model. -/
abbrev HandleH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :=
  HandleCocycles x ⧸ LinearMap.range (handleCoboundary x C)

/-- Restriction from the handle to its outgoing surface on first deformation cohomology. -/
noncomputable def handleOutgoingH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    HandleH1 x C →ₗ[ℝ] SurfaceH1 (handleExtend r ζ g (x, C)) :=
  (LinearMap.range (handleCoboundary x C)).mapQ _ (handleOutgoingCocycles x C) (by
    rintro _ ⟨Y, rfl⟩
    exact ⟨Y, (handleOutgoingCocycles_handleCoboundary x C Y).symm⟩)

@[simp]
theorem handleOutgoingH1_mk (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (w : HandleCocycles x) :
    handleOutgoingH1 x C (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (handleOutgoingCocycles x C w) := (rfl)

/-- Restriction to the outgoing surface is injective on first deformation cohomology, including
at reducible tuples: an outgoing coboundary comes from the same infinitesimal conjugation on the
handle. -/
theorem handleOutgoingH1_injective (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    Function.Injective (handleOutgoingH1 x C) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ w =>
    rw [LinearMap.mem_ker, handleOutgoingH1_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨Y, hY⟩ := hq
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨Y, handleOutgoingCocycles_injective x C
      ((handleOutgoingCocycles_handleCoboundary x C Y).trans hY)⟩

/-- Forgetting the core variation gives restriction to the incoming surface on cohomology. -/
noncomputable def handleIncomingH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    HandleH1 x C →ₗ[ℝ] SurfaceH1 x :=
  (LinearMap.range (handleCoboundary x C)).mapQ _ (LinearMap.fst ℝ _ _) (by
    rintro _ ⟨Y, rfl⟩
    exact ⟨Y, rfl⟩)

@[simp]
theorem handleIncomingH1_mk (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (w : HandleCocycles x) :
    handleIncomingH1 x C (Submodule.Quotient.mk w) = Submodule.Quotient.mk w.1 := (rfl)

/-- Every incoming infinitesimal deformation extends across the handle. -/
theorem handleIncomingH1_surjective (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    Function.Surjective (handleIncomingH1 x C) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ w => exact ⟨Submodule.Quotient.mk (w, 0), handleIncomingH1_mk x C (w, 0)⟩

/-- Vary the core holonomy while keeping the incoming tuple fixed. -/
noncomputable def handleVerticalH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    specialUnitaryLieAlgebra (Fin r) →ₗ[ℝ] HandleH1 x C :=
  (LinearMap.range (handleCoboundary x C)).mkQ.comp (LinearMap.inr ℝ _ _)

@[simp]
theorem handleVerticalH1_apply (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (v : specialUnitaryLieAlgebra (Fin r)) :
    handleVerticalH1 x C v = Submodule.Quotient.mk (0, v) := (rfl)

/-- The deformations vanishing at the incoming end are precisely the core variations, even for
reducible incoming tuples. -/
theorem range_handleVerticalH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    LinearMap.range (handleVerticalH1 x C) = LinearMap.ker (handleIncomingH1 x C) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    simp [LinearMap.mem_ker]
  · intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ w =>
      rw [LinearMap.mem_ker, handleIncomingH1_mk, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨Y, hY⟩ := hq
      refine ⟨w.2 - (handleCoboundary x C Y).2, ?_⟩
      have hw : (0, w.2 - (handleCoboundary x C Y).2) = w - handleCoboundary x C Y := by
        apply Prod.ext <;> simp [← hY]
      rw [handleVerticalH1_apply, hw, Submodule.Quotient.mk_sub]
      simp [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ Y)]

/-- At a primitive twist infinitesimal conjugation on the handle is injective. -/
theorem handleCoboundary_injective (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) : Function.Injective (handleCoboundary x C) := by
  intro Y Z h
  exact surfaceCoboundary_injective hζ x (congrArg Prod.fst h)

/-- For a primitive twist the vertical infinitesimal deformations form a copy of `𝔰𝔲(r)`.
Together with `range_handleVerticalH1` and `handleIncomingH1_surjective`, this gives the short
exact sequence from the core variations to handle cohomology to incoming surface cohomology. -/
theorem handleVerticalH1_injective (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) : Function.Injective (handleVerticalH1 x C) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, handleVerticalH1_apply, Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨Y, hY⟩ := hv
  have hY0 : Y = 0 := (surfaceCoboundary_injective hζ x).eq_iff.mp (by
    simpa using congrArg Prod.fst hY)
  simpa [hY0] using (congrArg Prod.snd hY).symm

/-- For a primitive twist the handle deformation cohomology has dimension
`(2g - 1)(r² - 1)`. This statement also covers rank one and every nonempty genus-zero case. -/
theorem finrank_handleH1 (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    finrank ℝ (HandleH1 x C) = (2 * g - 1) * (r * r - 1) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (handleCoboundary x C))
  rw [LinearMap.finrank_range_of_inj (handleCoboundary_injective hζ x C),
    finrank_specialUnitaryLieAlgebra, Fintype.card_fin, Module.finrank_prod,
    finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at hq
  have hz := finrank_ker_commutatorProductLinearizationSpecialUnitary
    (eq_zero_of_commute_relationSet_of_trace_eq_zero hζ x.property)
  exact Nat.add_right_cancel (hq.trans (congrArg (fun n ↦ n + (r * r - 1)) hz))

/-- **The infinitesimal stabilizer of the handle is that of the outgoing tuple.** An element of
`𝔰𝔲(r)` is killed by infinitesimal conjugation on the handle at `(x, C)` exactly when it is
killed by infinitesimal conjugation at the outgoing tuple `(x, (C, 1))`: both say that it commutes
with every entry of `x` and with `C`. -/
theorem ker_handleCoboundary (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    LinearMap.ker (handleCoboundary x C) =
      LinearMap.ker (commutatorProductCoboundary (handleExtend r ζ g (x, C)).val) := by
  ext Y
  have hC : star (C : Matrix (Fin r) (Fin r) ℂ) * Y * C = Y ↔
      Commute (Y : Matrix (Fin r) (Fin r) ℂ) C := by
    rw [Commute.symm_iff, commute_unitary_iff_star_left_conjugate
      (specialUnitaryGroup_le_unitaryGroup C.property)]
  rw [mem_ker_commutatorProductCoboundary_iff, coe_handleExtend_apply, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← mem_ker_commutatorProductCoboundary_iff, LinearMap.mem_ker, LinearMap.mem_ker,
    Prod.ext_iff, handleCoboundary_fst, ← hC, ← sub_eq_zero (b := (Y : Matrix (Fin r) (Fin r) ℂ)),
    ← coe_handleCoboundary_snd_apply x C Y]
  simp [← Subtype.coe_inj]

/-- The handle deformation space has half the combined dimension of the deformation spaces at
its two ends, for every twist, including at reducible tuples: both sides are
`(4g - 2)(r² - 1) + 2 dim H⁰(x) + 2 dim H⁰(x, (C, 1))`. -/
theorem two_mul_finrank_handleH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    2 * finrank ℝ (HandleH1 x C) =
      finrank ℝ (SurfaceH1 x) + finrank ℝ (SurfaceH1 (handleExtend r ζ g (x, C))) := by
  have hq : finrank ℝ (HandleH1 x C) + finrank ℝ (LinearMap.range (handleCoboundary x C)) =
      finrank ℝ (HandleCocycles x) :=
    Submodule.finrank_quotient_add_finrank _
  rw [Module.finrank_prod, finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at hq
  have hr := LinearMap.finrank_range_add_finrank_ker (handleCoboundary x C)
  rw [ker_handleCoboundary, finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at hr
  have hz : finrank ℝ (surfaceCocycles x) + (r * r - 1) =
      2 * g * (r * r - 1) + finrank ℝ (LinearMap.ker (commutatorProductCoboundary x.val)) :=
    finrank_ker_commutatorProductLinearizationSpecialUnitary_add x.val
  -- The Euler formula for the first cohomology at each end.
  have hx : finrank ℝ (SurfaceH1 x) + 2 * (r * r - 1) =
      2 * g * (r * r - 1) + 2 * finrank ℝ (LinearMap.ker (commutatorProductCoboundary x.val)) := by
    unfold SurfaceH1
    rw [range_surfaceCoboundary]
    exact finrank_ker_quotient_range_commutatorProductCoboundary_add x.property
  have hy : finrank ℝ (SurfaceH1 (handleExtend r ζ g (x, C))) + 2 * (r * r - 1) =
      2 * (g + 1) * (r * r - 1) + 2 * finrank ℝ
        (LinearMap.ker (commutatorProductCoboundary (handleExtend r ζ g (x, C)).val)) := by
    unfold SurfaceH1
    rw [range_surfaceCoboundary]
    exact finrank_ker_quotient_range_commutatorProductCoboundary_add
      (handleExtend r ζ g (x, C)).property
  rw [show 2 * (g + 1) * (r * r - 1) = 2 * g * (r * r - 1) + 2 * (r * r - 1) by ring] at hy
  omega

end GaugeModuli

end TauCeti
