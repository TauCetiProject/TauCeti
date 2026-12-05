/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# Density of finite ideles in the idele class group

Weak approximation at the infinite places makes the diagonal image of the nonzero field
elements dense in the infinite idele group. In the idele class group one may divide out
such a diagonal element, so the image of the finite ideles is dense even though the finite
ideles themselves do not approximate general ideles before passing to classes.
-/

public section
noncomputable section

open IsDedekindDomain Topology
open scoped NumberField

namespace NumberField.InfiniteAdeleRing

/-- Weak approximation at the infinite places, restricted to units. -/
theorem denseRange_unitsMap_algebraMap (K : Type*) [Field K] [NumberField K] :
    DenseRange (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom) := by
  have he : IsOpenEmbedding (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) :=
    IsOpenUnits.isOpenEmbedding_unitsVal
  apply dense_iff_inter_open.mpr
  intro U hU hne
  have hU' := he.isOpenMap U hU
  obtain ⟨a, u, hu, heq⟩ :=
    (denseRange_algebraMap K).exists_mem_open hU' (hne.image Units.val)
  have ha : a ≠ 0 := by
    rintro rfl
    exact u.ne_zero (heq.trans (map_zero _))
  refine ⟨u, hu, ⟨Units.mk0 a ha, Units.ext ?_⟩⟩
  simpa only [Units.coe_map, Units.val_mk0, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass] using heq.symm

end NumberField.InfiniteAdeleRing

namespace NumberField.IdeleClassGroup

section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Send a finite idele to the class of the idele with infinite component `1`. -/
def ofFiniteIdele : (FiniteAdeleRing R K)ˣ →ₜ* IdeleClassGroup R K where
  toMonoidHom := (QuotientGroup.mk' _).comp (IdeleGroup.ofFiniteIdele R K)
  continuous_toFun := continuous_quot_mk.comp (IdeleGroup.continuous_ofFiniteIdele _ _)

/-- Take the class of a finite idele after adjoining the trivial infinite component. -/
@[simp] theorem ofFiniteIdele_apply (a : (FiniteAdeleRing R K)ˣ) :
    ofFiniteIdele R K a = QuotientGroup.mk (IdeleGroup.ofFiniteIdele R K a) := (rfl)

end

/-- The finite ideles have dense image in the idele class group. -/
theorem denseRange_ofFiniteIdele (K : Type*) [Field K] [NumberField K] :
    DenseRange (ofFiniteIdele (𝓞 K) K) := by
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  let f : Kˣ → (InfiniteAdeleRing K)ˣ := Units.map (algebraMap K _).toMonoidHom
  let q : IdeleGroup (𝓞 K) K →* IdeleClassGroup (𝓞 K) K := QuotientGroup.mk' _
  have hd : DenseRange (fun p : Kˣ × (FiniteAdeleRing (𝓞 K) K)ˣ ↦ q (e.symm (f p.1, p.2))) :=
    (QuotientGroup.mk_surjective.denseRange.comp e.symm.surjective.denseRange
      (continuous_quot_mk : Continuous q)).comp
        ((InfiniteAdeleRing.denseRange_unitsMap_algebraMap K).prodMap denseRange_id)
        ((continuous_quot_mk : Continuous q).comp e.symm.continuous)
  refine Dense.mono ?_ hd
  rintro _ ⟨⟨a, b⟩, rfl⟩
  let b₀ := FiniteAdeleRing.unitEmbedding (𝓞 K) K a
  refine ⟨b₀⁻¹ * b, ?_⟩
  have hmul : e.symm (f a, b) = IdeleGroup.unitEmbedding (𝓞 K) K a *
      IdeleGroup.ofFiniteIdele (𝓞 K) K (b₀⁻¹ * b) := by
    apply Units.ext
    calc
      _ = ((f a : InfiniteAdeleRing K), (b : FiniteAdeleRing (𝓞 K) K)) := rfl
      _ = _ := by
        refine Prod.ext ?_ ?_
        · simp only [Units.val_mul, IdeleGroup.val_unitEmbedding_apply,
            IdeleGroup.coe_ofFiniteIdele, Prod.fst_mul, AdeleRing.algebraMap_fst_def, mul_one]
          rfl
        · have hb : b₀ * (b₀⁻¹ * b) = b := by simp
          have hb₀ : (b₀ : FiniteAdeleRing (𝓞 K) K) = algebraMap K _ (a : K) := rfl
          simpa only [Units.val_mul, IdeleGroup.val_unitEmbedding_apply,
            IdeleGroup.coe_ofFiniteIdele, Prod.snd_mul, AdeleRing.algebraMap_snd_def, ← hb₀] using
            congrArg Units.val hb.symm
  have hq : q (IdeleGroup.unitEmbedding (𝓞 K) K a) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  calc
    ofFiniteIdele (𝓞 K) K (b₀⁻¹ * b) = q (IdeleGroup.ofFiniteIdele (𝓞 K) K (b₀⁻¹ * b)) :=
      ofFiniteIdele_apply _ _ _
    _ = q (e.symm (f a, b)) := by
      rw [hmul, q.map_mul, hq]
      exact (one_mul (q (IdeleGroup.ofFiniteIdele (𝓞 K) K (b₀⁻¹ * b)))).symm

end NumberField.IdeleClassGroup
