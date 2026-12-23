/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Homology.ModuleCat.LocallyFiniteOrdinaryProjection
public import TauCeti.RingTheory.AdicCompletion.FactorialPower
import Mathlib.Data.Int.Interval
import TauCeti.Algebra.Homology.ModuleCat.FiniteHom
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Finiteness.Cardinality

/-!
# The ordinary idempotent of an endomorphism of a perfect complex

Let `R` be a noetherian ring, `I` an ideal of `R` with `R` `I`-adically complete and `R ⧸ I`
finite; for instance `R` a complete noetherian local ring with finite residue field and `I` its
maximal ideal. Let `C` be a complex of finite `R`-modules with only finitely many nonzero terms.
Its endomorphism algebra in the homotopy category is then a finite `R`-algebra, so every
endomorphism `t` of `C` in the homotopy category has a factorial idempotent
`e_t = lim_n t ^ n !` (`Ideal.factorialIdempotent`), lying in `R[t]`.

This file computes `e_t` from any chain representative `T` of `t`. The degreewise ordinary
projector `e_T` of `T` (`HomologicalComplex.Hom.IsLocallyFinite.ordinaryProjection`), whose
component in degree `i` is the pointwise limit of the factorial powers of `T_i`, is already the
factorial idempotent of `T` in the finite algebra of chain endomorphisms
(`HomologicalComplex.Hom.IsLocallyFinite.factorialIdempotent_eq_ordinaryProjection`); its class
in the homotopy category is `e_t`
(`HomologicalComplex.Hom.IsLocallyFinite.quotient_map_ordinaryProjection`). So `e_t` splits in
the homotopy category: the ordinary summand `C_ord = ker (𝟙 - e_T)` is a retract of `C` cut out by
`e_t`, a summand of `C` in each degree. When the terms of `C` are moreover projective, the summand
is again a complex of finite projective modules in the same range of degrees.

The result is Khare and Thorne's ordinary part of a perfect complex: for a bounded complex `C`
of finite projective modules over a complete noetherian local ring with finite residue field,
the idempotent `e_t` is the unique idempotent of the homotopy endomorphism ring that lies in
`R[t]`, is the limit of the factorial powers `t ^ n !`, and is split by a bounded complex of
finite projective modules (`HomotopyCategory.existsUnique_ordinaryIdempotent`). The splitting is
produced from a chain representative rather than from idempotent completeness of the homotopy
category.

## Main results

* `HomologicalComplex.Hom.IsLocallyFinite.factorialIdempotent_eq_ordinaryProjection`: the
  degreewise ordinary projector of a chain endomorphism is its factorial idempotent among chain
  endomorphisms.
* `HomologicalComplex.Hom.IsLocallyFinite.quotient_map_ordinaryProjection`: its class in the
  homotopy category is the factorial idempotent of the class of `T`.
* `HomotopyCategory.existsUnique_ordinaryIdempotent`: Khare and Thorne's ordinary idempotent of
  an endomorphism of a bounded complex of finite projective modules, and its splitting.

## References

* C. Khare and J. Thorne, *Potential automorphy and the Leopoldt conjecture*, Amer. J. Math. 139
  (2017), §2.2 (good complexes) and §2.4, Lemmas 2.10 and 2.12.
-/

public section

open CategoryTheory Filter Limits
open scoped Nat

universe v u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R} [IsAdicComplete I R]
  {ι : Type*} {c : ComplexShape ι}

namespace HomologicalComplex.Hom.IsLocallyFinite

variable [∀ n, Finite (R ⧸ I ^ n)] {C : HomologicalComplex (ModuleCat.{v} R) c}
  [∀ i, Module.Finite R (C.X i)] [∀ i, IsAdicComplete I (C.X i)] {T : C ⟶ C}
  (hT : T.IsLocallyFinite I)

/-- On a complex of finite modules over an `I`-adically complete noetherian ring, with finitely
many nonzero terms, the degreewise ordinary projector of a chain endomorphism `T` is the factorial
idempotent of `T` in the finite algebra of chain endomorphisms: the factorial powers `T ^ m !`
converge to it `I`-adically in `End C`, not only pointwise in each degree. -/
theorem factorialIdempotent_eq_ordinaryProjection (hC : {i | ¬IsZero (C.X i)}.Finite) :
    I.factorialIdempotent (End.of T) = End.of hT.ordinaryProjection := by
  have := isNoetherian_hom (D := C) hC
  have : Module.Finite R (End C) := .equiv End.linearEquiv.symm
  have : IsAdicComplete I (End C) := .of_finite I _
  refine End.ext (hom_ext _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  dsimp only
  rw [ordinaryProjection_f]
  -- In degree `i`, both sides are the `I`-adic limit of `T_i ^ m ! x`.
  refine ((hT.isLocallyFinite_f i).ordinaryProjection_apply_eq_of_eventually_sub_mem
    fun n ↦ ?_).symm
  filter_upwards
    [Ideal.eventually_pow_factorial_sub_factorialIdempotent_mem (I := I) (End.of T) n] with m hm
  -- Evaluation at `x` in degree `i` is `R`-linear on chain endomorphisms.
  let ev : End C →ₗ[R] C.X i :=
    { toFun e := (e.asHom.f i).hom x
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
  simpa [ev, moduleCat_pow_f] using Submodule.smul_top_le_comap_smul_top (I ^ n) ev hm

/-- On a complex of finite modules over an `I`-adically complete noetherian ring, with finitely
many nonzero terms, the class in the homotopy category of the degreewise ordinary projector of a
chain endomorphism `T` is the factorial idempotent `lim_m t ^ m !` of the class `t` of `T`. -/
theorem quotient_map_ordinaryProjection (hC : {i | ¬IsZero (C.X i)}.Finite) :
    (HomotopyCategory.quotient (ModuleCat.{v} R) c).map hT.ordinaryProjection =
      (I.factorialIdempotent
        (End.of ((HomotopyCategory.quotient (ModuleCat.{v} R) c).map T))).asHom := by
  let K := HomotopyCategory.quotient (ModuleCat.{v} R) c
  have := isNoetherian_hom (D := C) hC
  have : Module.Finite R (End C) := .equiv End.linearEquiv.symm
  have : IsAdicComplete I (End C) := .of_finite I _
  have := HomotopyCategory.isNoetherian_hom (D := C) hC
  have : Module.Finite R (End (K.obj C)) := .equiv End.linearEquiv.symm
  have : IsAdicComplete I (End (K.obj C)) := .of_finite I _
  have hK : K.mapEndAlgHom R C (End.of T) = End.of (K.map T) :=
    End.ext (K.mapEndAlgHom_asHom R C _)
  rw [← hK, ← (K.mapEndAlgHom R C).map_factorialIdempotent,
    hT.factorialIdempotent_eq_ordinaryProjection hC, Functor.mapEndAlgHom_asHom]

end HomologicalComplex.Hom.IsLocallyFinite

namespace HomotopyCategory

variable [Finite (R ⧸ I)]

variable (I) in
/-- **Khare and Thorne's ordinary idempotent of a perfect complex.** Let `R` be a noetherian ring
that is `I`-adically complete with `R ⧸ I` finite, for instance a complete noetherian local ring
with finite residue field and `I` its maximal ideal. Let `C` be a bounded complex of finite
projective `R`-modules, concentrated in degrees `[a, b]`, and `t` an endomorphism of `C` in the
homotopy category. There is a unique idempotent `e` of the homotopy endomorphism ring which lies
in `R[t]`, is the `I`-adic limit of the factorial powers `t ^ n !`, and is split: `e = r ≫ i` for
a retract `(i, r)` of `C` in the homotopy category by a complex of finite projective modules
concentrated in degrees `[a, b]`.

The idempotent is the factorial idempotent `Ideal.factorialIdempotent I t`. For any chain
representative `T` of `t` it is the class of the degreewise ordinary projector of `T`
(`HomologicalComplex.Hom.IsLocallyFinite.quotient_map_ordinaryProjection`), and the ordinary
summand `ker (𝟙 - e_T)` splits it. -/
theorem existsUnique_ordinaryIdempotent (C : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [C.IsStrictlyGE a] [C.IsStrictlyLE b] [∀ i, Module.Finite R (C.X i)]
    [∀ i, Module.Projective R (C.X i)]
    (t : End ((quotient (ModuleCat.{v} R) (.up ℤ)).obj C)) :
    ∃! e : End ((quotient (ModuleCat.{v} R) (.up ℤ)).obj C),
      IsIdempotentElem e ∧ e ∈ Algebra.adjoin R {t} ∧
      (∀ n, ∀ᶠ k in atTop, t ^ (k !) - e ∈ I ^ n • (⊤ : Submodule R _)) ∧
      ∃ D : CochainComplex (ModuleCat.{v} R) ℤ, D.IsStrictlyGE a ∧ D.IsStrictlyLE b ∧
        (∀ i, Module.Finite R (D.X i) ∧ Module.Projective R (D.X i)) ∧
        ∃ h : Retract ((quotient (ModuleCat.{v} R) (.up ℤ)).obj D)
          ((quotient (ModuleCat.{v} R) (.up ℤ)).obj C), h.r ≫ h.i = e.asHom := by
  let K := quotient (ModuleCat.{v} R) (.up ℤ)
  have hC : {i | ¬IsZero (C.X i)}.Finite := (Set.finite_Icc a b).subset fun i hi ↦
    ⟨not_lt.1 fun h ↦ hi (C.isZero_of_isStrictlyGE a i h),
      not_lt.1 fun h ↦ hi (C.isZero_of_isStrictlyLE b i h)⟩
  have (n : ℕ) : Finite (R ⧸ I ^ n) := Ideal.finite_quotient_pow (IsNoetherian.noetherian I) n
  have (i : ℤ) : IsAdicComplete I (C.X i) := .of_finite I _
  have := isNoetherian_hom (D := C) hC
  have : Module.Finite R (End (K.obj C)) := .equiv End.linearEquiv.symm
  have : IsAdicComplete I (End (K.obj C)) := .of_finite I _
  obtain ⟨T, hT⟩ := K.map_surjective t.asHom
  obtain rfl : End.of (K.map T) = t := End.ext hT
  have hTI : T.IsLocallyFinite I := HomologicalComplex.Hom.isLocallyFinite_of_finite
  refine ⟨I.factorialIdempotent (End.of (K.map T)),
    ⟨Ideal.isIdempotentElem_factorialIdempotent _, Ideal.factorialIdempotent_mem_adjoin _,
    Ideal.eventually_pow_factorial_sub_factorialIdempotent_mem _, ?_⟩,
    fun e he ↦ (Ideal.factorialIdempotent_eq_of_eventually_sub_mem he.2.2.1).symm⟩
  -- The ordinary summand `ker (𝟙 - e_T)` is a retract of `C` cut out by `e_T`, hence by `e`, and a
  -- summand of `C` in each degree.
  let hR := TauCeti.kernelIdSubRetract hTI.ordinaryProjection_comp_ordinaryProjection
  let D := kernel (𝟙 C - hTI.ordinaryProjection)
  let h (i : ℤ) : Retract (D.X i) (C.X i) :=
    ⟨hR.i.f i, hR.r.f i, by rw [← HomologicalComplex.comp_f, hR.retract, HomologicalComplex.id_f]⟩
  have hri (i : ℤ) : (h i).r.hom ∘ₗ (h i).i.hom = LinearMap.id := by
    rw [← ModuleCat.hom_comp, (h i).retract, ModuleCat.hom_id]
  have hzero (i : ℤ) (hi : IsZero (C.X i)) : IsZero (D.X i) := by
    rw [IsZero.iff_id_eq_zero, ← (h i).retract, hi.eq_zero_of_src (h i).r, comp_zero]
  refine ⟨D, (CochainComplex.isStrictlyGE_iff _ a).2
      fun i hi ↦ hzero i (C.isZero_of_isStrictlyGE a i hi),
    (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi ↦ hzero i (C.isZero_of_isStrictlyLE b i hi),
    fun i ↦ ⟨?_, .of_split (h i).i.hom (h i).r.hom (hri i)⟩, hR.map K, ?_⟩
  · exact .of_surjective (h i).r.hom
      (Function.LeftInverse.surjective fun y ↦ LinearMap.congr_fun (hri i) y)
  · rw [Retract.map_r, Retract.map_i, ← Functor.map_comp, TauCeti.kernelIdSubRetract_i,
      TauCeti.kernelIdSubRetract_r_ι, hTI.quotient_map_ordinaryProjection hC]

end HomotopyCategory
