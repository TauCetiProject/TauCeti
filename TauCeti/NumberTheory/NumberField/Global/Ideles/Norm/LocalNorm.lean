/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Range
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm

/-!
# Principal ideles that are idele norms

For an extension `L/K` of number fields, the main result,
`unitEmbedding_mem_range_ideleNormMap_iff`, says that `x ∈ Kˣ` is a norm at every place
(`TauCeti.GlobalNumberFields.IsLocalNormEverywhere`) exactly when its principal idele is the norm
of an idele of `L`. It is the principal case of the placewise criterion
`mem_range_ideleNormMap_iff`. With the Hasse norm theorem for cyclic extensions, which identifies
global norms with principal ideles that are idele norms, it turns the Hasse norm principle into a
statement about norm equations in the completions. The easy half of that principle holds for
every extension: a global norm is a norm everywhere (`isLocalNormEverywhere_normUnits`).
At a single finite place `v`, `isFiniteLocalNorm_of_finiteAdeleNorm_apply_eq` extracts the local
norm condition from the `v`-component of `finiteAdeleNorm`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §2 (norms of ideles) and §4 (the Hasse norm
  theorem).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

/-- **Principal idele norms are local norms everywhere.** For an extension `L/K` of number fields,
the principal idele of `x ∈ Kˣ` is the norm of an idele of `L` exactly when `x` is a norm from the
local étale algebra `K_v ⊗[K] L` at every finite and every infinite place `v` of `K`. -/
theorem unitEmbedding_mem_range_ideleNormMap_iff (x : Kˣ) :
    IdeleGroup.unitEmbedding (𝓞 K) K x ∈ (ideleNormMap K L).toMonoidHom.range ↔
      IsLocalNormEverywhere K L x := by
  simp only [mem_range_ideleNormMap_iff, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
    InfinitePlace.ideleInfiniteCoord_unitEmbedding, isLocalNormEverywhere_def,
    isFiniteLocalNorm_def, isInfiniteLocalNorm_def]

/-- **A global norm is a local norm everywhere.** This is the easy half of the Hasse norm
principle, valid for every extension of number fields. -/
theorem isLocalNormEverywhere_normUnits (y : Lˣ) :
    IsLocalNormEverywhere K L (Algebra.normUnits K y) :=
  (unitEmbedding_mem_range_ideleNormMap_iff _).mp
    ⟨IdeleGroup.unitEmbedding (𝓞 L) L y, ideleNormMap_unitEmbedding K L y⟩

open scoped AdicCompletionExtension in
/-- If the `v`-component of `finiteAdeleNorm K L t` equals the image of `k ∈ Kˣ` in `K_v`,
then `k` is a local norm at the finite place `v`. -/
theorem isFiniteLocalNorm_of_finiteAdeleNorm_apply_eq (v : HeightOneSpectrum (𝓞 K))
    {t : FiniteAdeleRing (𝓞 L) L} {k : Kˣ}
    (hk : finiteAdeleNorm K L t v = algebraMap K (v.adicCompletion K) k) :
    IsFiniteLocalNorm K L v k := by
  have : Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} := Fintype.ofFinite _
  rw [finiteAdeleNorm_apply, finprod_eq_prod_of_fintype] at hk
  have htw (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) : t w.val ≠ 0 := by
    have : w.val.asIdeal.LiesOver v.asIdeal := w.property
    intro h0
    have hne : algebraMap K (v.adicCompletion K) k ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K (v.adicCompletion K)).injective
        (mem_nonZeroDivisors_of_ne_zero k.ne_zero)
    rw [← hk] at hne
    exact hne (Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h0, Algebra.norm_zero]))
  rw [isFiniteLocalNorm_iff]
  refine ⟨fun w ↦ Units.mk0 (t w.val) (htw w), ?_⟩
  apply Units.ext
  rw [← Units.coeHom_apply, map_finprod _ (Set.toFinite _), finprod_eq_prod_of_fintype]
  simpa only [Units.coeHom_apply, Algebra.coe_normUnits, Units.val_mk0, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using hk

end TauCeti.GlobalNumberFields
