/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.IsOpenUnits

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

namespace NumberField.IdeleClassGroup

/-- The finite ideles have dense image in the idele class group. -/
theorem denseRange_ofFiniteIdele (K : Type*) [Field K] [NumberField K] :
    DenseRange (ofFiniteIdele (𝓞 K) K) := by
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  let f : Kˣ → (InfiniteAdeleRing K)ˣ := Units.map (algebraMap K _).toMonoidHom
  let q : IdeleGroup (𝓞 K) K →* IdeleClassGroup (𝓞 K) K := QuotientGroup.mk' _
  have hf : DenseRange f :=
    DenseRange.units_map (f := (algebraMap K (InfiniteAdeleRing K)).toMonoidWithZeroHom)
      (InfiniteAdeleRing.denseRange_algebraMap K)
  have hd : DenseRange (fun p : Kˣ × (FiniteAdeleRing (𝓞 K) K)ˣ ↦ q (e.symm (f p.1, p.2))) :=
    (QuotientGroup.mk_surjective.denseRange.comp e.symm.surjective.denseRange
      (continuous_quot_mk : Continuous q)).comp (hf.prodMap denseRange_id)
        ((continuous_quot_mk : Continuous q).comp e.symm.continuous)
  refine Dense.mono ?_ hd
  rintro _ ⟨⟨a, b⟩, rfl⟩
  let b₀ := FiniteAdeleRing.unitEmbedding (𝓞 K) K a
  refine ⟨b₀⁻¹ * b, ?_⟩
  have hmul : e.symm (f a, b) = IdeleGroup.unitEmbedding (𝓞 K) K a *
      IdeleGroup.ofFiniteIdele (𝓞 K) K (b₀⁻¹ * b) := by
    apply Units.ext
    calc
      -- The inverse product-units equivalence pairs the underlying values.
      _ = ((f a : InfiniteAdeleRing K), (b : FiniteAdeleRing (𝓞 K) K)) := rfl
      _ = _ := by
        refine Prod.ext ?_ ?_
        · simp only [f, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
            Units.val_mul, IdeleGroup.val_unitEmbedding_apply, IdeleGroup.coe_ofFiniteIdele,
            Prod.fst_mul, AdeleRing.algebraMap_fst_def, mul_one]
        · have hb : b₀ * (b₀⁻¹ * b) = b := by simp
          have hb₀ : (b₀ : FiniteAdeleRing (𝓞 K) K) = algebraMap K _ (a : K) :=
            FiniteAdeleRing.unitEmbedding_apply (𝓞 K) a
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
