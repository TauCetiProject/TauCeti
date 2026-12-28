/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.AdjointAction.Regular
public import TauCeti.Algebra.Lie.Sl2.SlodowySlice.Restriction
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Lie.HighestWeight.BasicInvariants
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Regular
import TauCeti.Algebra.Lie.Sl2.BaseChange
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.BaseChange
import TauCeti.RingTheory.GradedAlgebra.AlgebraicIndependent

/-!
# The Kostant slice

Let `L` be a Lie algebra with nondegenerate Killing form over a field `K` of characteristic zero,
not necessarily split, and let `(h, e, f)` be an `sl₂` triple with `e` regular,
that is, with centralizer of minimal dimension. **Kostant's theorem** says that restriction to the
slice `e + ker (ad f)` is an isomorphism from the algebra `S(L*)^L` of invariant polynomial
functions on `L` onto the algebra `S((ker (ad f))*)` of all polynomial functions on the slice
(`IsSl2Triple.lieInvariantsEquivSlodowySlice`): the slice maps isomorphically to the adjoint
quotient. In particular every `K`-point of the adjoint quotient is the image of exactly one
`K`-point of the slice (`IsSl2Triple.existsUnique_lift_eval_eq`).

The classical slice `f + ker (ad e)` of a principal triple `(2ρ^∨, e, f)` is the case of the triple
`IsSl2Triple.symm`, with `f` in the role of `e`; see
`TauCeti.Algebra.Lie.Sl2.SlodowySlice.Principal`.

## The proof

Injectivity holds for every triple (`IsSl2Triple.restrictAffine_injOn_lieInvariants`). For
surjectivity suppose first that `K` is algebraically closed. By Chevalley's theorem `S(L*)^L` is a
polynomial algebra on `r = rank L` homogeneous invariants, of degrees `dⱼ` with
`2 * ∑ dⱼ = dim L + r`. Their restrictions to the slice are algebraically independent and weighted
homogeneous of weights `2 * dⱼ`, for weights `nᵢ + 2` of the coordinates. As `e` is regular there
are also `r` coordinates, and `∑ (nᵢ + 2) = dim L + r`. Algebraically independent homogeneous
elements of a graded polynomial algebra, as many as the generators and of the same total degree,
generate it (`TauCeti.GradedAlgebra.bijective_aeval_of_sum_le`).

Over a general field `K` with algebraic closure `A`, extend a polynomial function `q` on the slice
to `A`, take the invariant of `A ⊗ L` restricting to it, and push it down to `L` along a `K`-linear
retraction `A → K` (`TauCeti.SymmetricAlgebra.exists_mem_lieInvariants_lift_eval_eq`).

## Main definitions

* `IsSl2Triple.lieInvariantsEquivSlodowySlice`: Kostant's isomorphism.

## Main results

* `IsSl2Triple.exists_mem_lieInvariants_restrictAffine_eq`: every polynomial function on the slice
  is the restriction of an invariant polynomial function.
* `IsSl2Triple.bijective_restrictAffine_comp_val`: the restriction from the invariant polynomial
  functions to the slice is bijective.
* `IsSl2Triple.existsUnique_lift_eval_eq`: the slice meets the fibre of the adjoint quotient over
  each `K`-point in exactly one `K`-point.
* `IsSl2Triple.exists_bijective_aeval_restrictAffine_eq_ι`: `S(L*)^L` is a polynomial algebra on
  homogeneous invariants that restrict to linear coordinates on the slice, of degrees
  `(nᵢ + 2) / 2`.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. **85** (1963),
  327–404, Theorem 7 and §4.
* P. Slodowy, *Simple Singularities and Simple Algebraic Groups*, Lecture Notes in Mathematics
  815, Springer, 1980, §7.4 and §8.
-/

public section

open LieAlgebra Module _root_.SymmetricAlgebra TauCeti TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace IsSl2Triple

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] {h e f : L}

/-- Surjectivity of the restriction to the slice over an algebraically closed field, by comparing
the degrees of the basic invariants with the weights of the coordinates of the slice. -/
private theorem exists_mem_lieInvariants_restrictAffine_eq_of_isAlgClosed [IsAlgClosed K]
    (t : IsSl2Triple h e f) (he : IsCentralizerRegular K e)
    (q : _root_.SymmetricAlgebra K (Dual K (LinearMap.ker (ad K L f)))) :
    ∃ p ∈ lieInvariants K L (Dual K L), restrictAffine e (LinearMap.ker (ad K L f)) p = q := by
  classical
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  obtain ⟨g, d, hg, hbij, hsum⟩ := exists_bijective_aeval_lieInvariants_dual_two_mul_sum_eq K L
  obtain ⟨b, n, hb, hn⟩ := t.exists_basis_ker_ad_f K
  have hr : finrank K (LinearMap.ker (ad K L f)) = LieAlgebra.rank K L := by
    rw [← t.finrank_ker_ad_e_eq_finrank_ker_ad_f, ← isCentralizerRegular_iff_finrank_ker_ad_eq_rank]
    exact he
  let ρ : lieInvariants K L (Dual K L) →ₐ[K] MvPolynomial _ K :=
    ((equivMvPolynomial b.dualBasis).toAlgHom.comp
      (restrictAffine e (LinearMap.ker (ad K L f)))).comp (lieInvariants K L (Dual K L)).val
  have hρ : Function.Injective ρ := fun p q hpq ↦ Subtype.ext <|
    t.restrictAffine_injOn_lieInvariants p.property q.property <|
      (equivMvPolynomial b.dualBasis).injective hpq
  have hρg (i) : ρ (g i) ∈
      MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ n i + 2) (2 * d i) :=
    t.isWeightedHomogeneous_equivMvPolynomial_restrictAffine b hb (hg i).2
      (mem_lieInvariants.1 (g i).property h)
  have hcomp : MvPolynomial.aeval (fun i ↦ ρ (g i)) = ρ.comp (MvPolynomial.aeval g) :=
    (MvPolynomial.comp_aeval g ρ).symm
  let := MvPolynomial.weightedGradedAlgebra K (fun i ↦ n i + 2)
  have hX : MvPolynomial.aeval (R := K) (MvPolynomial.X (R := K)) = AlgHom.id K
      (MvPolynomial (Fin (finrank K (LinearMap.ker (ad K L f)))) K) := MvPolynomial.aeval_X_left
  have key := GradedAlgebra.bijective_aeval_of_sum_le
    (MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ n i + 2)) (g := MvPolynomial.X)
    (e := fun i ↦ n i + 2) (fun i ↦ MvPolynomial.isWeightedHomogeneous_X K _ i)
    (by rw [hX]; exact Function.bijective_id) (fun i ↦ by omega) hρg
    (by rw [algebraicIndependent_iff_injective_aeval, hcomp]; exact hρ.comp hbij.1)
    (by simp [hr])
    (by
      have : ∑ i, (n i + 2) = ∑ i, (n i + 1) + LieAlgebra.rank K L := by
        rw [← hr]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        ring
      rw [← Finset.mul_sum, hsum, this, hn])
  rw [hcomp] at key
  obtain ⟨p, hp⟩ := key.2 (equivMvPolynomial b.dualBasis q)
  exact ⟨_, (MvPolynomial.aeval g p).property, (equivMvPolynomial b.dualBasis).injective hp⟩

/-- **Every polynomial function on the Kostant slice is the restriction of an invariant.** Let
`(h, e, f)` be an `sl₂` triple with `e` regular. Every polynomial function on `e + ker (ad f)` is
the restriction of an invariant polynomial function on `L`. -/
theorem exists_mem_lieInvariants_restrictAffine_eq (t : IsSl2Triple h e f)
    (he : IsCentralizerRegular K e)
    (q : _root_.SymmetricAlgebra K (Dual K (LinearMap.ker (ad K L f)))) :
    ∃ p ∈ lieInvariants K L (Dual K L), restrictAffine e (LinearMap.ker (ad K L f)) p = q := by
  let A := AlgebraicClosure K
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsKilling A (A ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K A L).mpr inferInstance
  have tA : IsSl2Triple ((1 : A) ⊗ₜ[K] h) ((1 : A) ⊗ₜ[K] e) ((1 : A) ⊗ₜ[K] f) :=
    t.baseChange fun h0 ↦ t.h_ne_zero <|
      Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := A) L (by simpa using h0)
  -- A `K`-linear retraction of `K → A`.
  obtain ⟨c, hc⟩ := (Algebra.linearMap K A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K A).injective)
  have hc (r : K) : c (algebraMap K A r) = r := LinearMap.congr_fun hc r
  -- Extend `q` to a polynomial function `Q` on `L`, and the restriction of `1 ⊗ Q` to the extended
  -- slice to an invariant polynomial function `P` on `A ⊗ L`.
  obtain ⟨Q, rfl⟩ := restrictAffine_surjective e (LinearMap.ker (ad K L f)) q
  obtain ⟨P, hP, hPQ⟩ := tA.exists_mem_lieInvariants_restrictAffine_eq_of_isAlgClosed
    (isCentralizerRegular_one_tmul_iff A |>.2 he)
    (restrictAffine _ _ (dualBaseChangeEquiv K L A (1 ⊗ₜ[K] Q)))
  obtain ⟨p, hp, hpP⟩ := exists_mem_lieInvariants_lift_eval_eq A c hP
  refine ⟨p, hp, eq_of_forall_lift_eval_eq fun v ↦ ?_⟩
  have hv : (1 : A) ⊗ₜ[K] (v : L) ∈ LinearMap.ker (ad A (A ⊗[K] L) ((1 : A) ⊗ₜ[K] f)) := by
    have := v.property
    rw [LinearMap.mem_ker, ad_apply] at this ⊢
    simp [this]
  have h := congrArg (lift (Dual.eval A _ ⟨_, hv⟩)) hPQ
  rw [lift_eval_restrictAffine, lift_eval_restrictAffine, ← TensorProduct.tmul_add,
    lift_eval_dualBaseChangeEquiv_tmul, one_mul] at h
  rw [lift_eval_restrictAffine, lift_eval_restrictAffine, hpP, h, hc]

/-- Kostant's slice theorem, for the composite of the inclusion of the invariants and the
restriction to the slice `e + ker (ad f)` of an `sl₂` triple `(h, e, f)` with `e` regular. -/
theorem bijective_restrictAffine_comp_val (t : IsSl2Triple h e f)
    (he : IsCentralizerRegular K e) :
    Function.Bijective ((restrictAffine e (LinearMap.ker (ad K L f))).comp
      (lieInvariants K L (Dual K L)).val) :=
  ⟨fun p q hpq ↦
      have : FiniteDimensional K L := TauCeti.finite_of_isKilling
      Subtype.ext (t.restrictAffine_injOn_lieInvariants p.property q.property hpq),
    fun q ↦
      let ⟨p, hp, hpq⟩ := t.exists_mem_lieInvariants_restrictAffine_eq he q
      ⟨⟨p, hp⟩, hpq⟩⟩

/-- **Kostant's slice theorem.** For an `sl₂` triple `(h, e, f)` with `e` regular, restriction to
`e + ker (ad f)` is an isomorphism from the algebra of invariant polynomial functions on `L` to the
algebra of polynomial functions on the slice. -/
noncomputable def lieInvariantsEquivSlodowySlice (t : IsSl2Triple h e f)
    (he : IsCentralizerRegular K e) :
    lieInvariants K L (Dual K L) ≃ₐ[K]
      _root_.SymmetricAlgebra K (Dual K (LinearMap.ker (ad K L f))) :=
  AlgEquiv.ofBijective _ (t.bijective_restrictAffine_comp_val he)

/-- Kostant's isomorphism sends an invariant polynomial function to its restriction to the slice. -/
@[simp]
theorem lieInvariantsEquivSlodowySlice_apply (t : IsSl2Triple h e f)
    (he : IsCentralizerRegular K e) (p : lieInvariants K L (Dual K L)) :
    t.lieInvariantsEquivSlodowySlice he p =
      restrictAffine e (LinearMap.ker (ad K L f)) (p : _root_.SymmetricAlgebra K (Dual K L)) :=
  (rfl)

/-- As an algebra map, Kostant's isomorphism is the composite of the inclusion of the invariants and
the restriction to the slice. -/
@[simp]
theorem lieInvariantsEquivSlodowySlice_toAlgHom (t : IsSl2Triple h e f)
    (he : IsCentralizerRegular K e) :
    (t.lieInvariantsEquivSlodowySlice he : _ →ₐ[K] _) =
      (restrictAffine e (LinearMap.ker (ad K L f))).comp (lieInvariants K L (Dual K L)).val := by
  ext p
  simp

/-- The inverse of Kostant's isomorphism extends a polynomial function on the slice to an invariant
polynomial function on `L`. -/
@[simp]
theorem restrictAffine_lieInvariantsEquivSlodowySlice_symm (t : IsSl2Triple h e f)
    (he : IsCentralizerRegular K e)
    (q : _root_.SymmetricAlgebra K (Dual K (LinearMap.ker (ad K L f)))) :
    restrictAffine e (LinearMap.ker (ad K L f))
        ((t.lieInvariantsEquivSlodowySlice he).symm q : _root_.SymmetricAlgebra K (Dual K L)) =
      q := by
  rw [← t.lieInvariantsEquivSlodowySlice_apply he, AlgEquiv.apply_symm_apply]

/-- **The slice meets each fibre of the adjoint quotient over a `K`-point exactly once.** For an
`sl₂` triple with `e` regular and a `K`-point `χ` of the adjoint quotient, there is exactly one
point `e + v` of the slice, `v ∈ ker (ad f)`, at which every invariant polynomial function `p` takes
the value `χ p`. -/
theorem existsUnique_lift_eval_eq (t : IsSl2Triple h e f) (he : IsCentralizerRegular K e)
    (χ : lieInvariants K L (Dual K L) →ₐ[K] K) :
    ∃! v : LinearMap.ker (ad K L f), ∀ p : lieInvariants K L (Dual K L),
      lift (Dual.eval K L (e + v)) (p : _root_.SymmetricAlgebra K (Dual K L)) = χ p := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  let E := t.lieInvariantsEquivSlodowySlice he
  obtain ⟨v, hv⟩ := exists_eq_lift_eval (χ.comp E.symm.toAlgHom)
  refine ⟨v, fun p ↦ ?_, fun w hw ↦ ?_⟩
  · have := DFunLike.congr_fun hv (E p)
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, E.symm_apply_apply,
      t.lieInvariantsEquivSlodowySlice_apply he, lift_eval_restrictAffine] at this
    exact this.symm
  · -- The linear forms on `ker (ad f)` are restrictions of invariants, and they separate points.
    refine (evalEquiv K _).injective (LinearMap.ext fun φ ↦ ?_)
    have h1 := hw (E.symm (ι K _ φ))
    have h2 := DFunLike.congr_fun hv (ι K _ φ)
    rw [← lift_eval_restrictAffine, t.restrictAffine_lieInvariantsEquivSlodowySlice_symm he] at h1
    simpa using h1.trans h2

/-- **Basic invariants from the slice.** Let `(h, e, f)` be an `sl₂` triple with `e` regular and `b`
a basis of `ker (ad f)` of eigenvectors of `ad h`, with eigenvalues `-nᵢ`. The invariant polynomial
functions `gᵢ` on `L` that restrict to the coordinates of `b` on the slice are polynomial generators
of `S(L*)^L`, and `gᵢ` is homogeneous of degree `dᵢ` with `2 * dᵢ = nᵢ + 2`. In particular the `nᵢ`
are even. -/
theorem exists_bijective_aeval_restrictAffine_eq_ι (t : IsSl2Triple h e f)
    (he : IsCentralizerRegular K e) {ι' : Type*} [Finite ι'] [DecidableEq ι']
    (b : Basis ι' K (LinearMap.ker (ad K L f))) {n : ι' → ℕ}
    (hb : ∀ i, ⁅h, (b i : L)⁆ = -(n i : K) • (b i : L)) :
    ∃ (g : ι' → lieInvariants K L (Dual K L)) (d : ι' → ℕ),
      (∀ i, 2 * d i = n i + 2 ∧
        (g i : _root_.SymmetricAlgebra K (Dual K L)) ∈ homogeneousSubmodule K (Dual K L) (d i) ∧
        restrictAffine e (LinearMap.ker (ad K L f)) (g i : _root_.SymmetricAlgebra K (Dual K L)) =
          ι K _ (b.dualBasis i)) ∧
      Function.Bijective (MvPolynomial.aeval (R := K) g) := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  let E := t.lieInvariantsEquivSlodowySlice he
  let g (i : ι') := E.symm (ι K _ (b.dualBasis i))
  have hg (i : ι') : restrictAffine e (LinearMap.ker (ad K L f))
      (g i : _root_.SymmetricAlgebra K (Dual K L)) = ι K _ (b.dualBasis i) :=
    t.restrictAffine_lieInvariantsEquivSlodowySlice_symm he _
  have hd (i : ι') := t.exists_mem_homogeneousSubmodule_of_isWeightedHomogeneous b hb
    (g i).property (N := n i + 2)
    (fun h0 ↦ b.dualBasis.ne_zero i (ι_injective K (Dual K (LinearMap.ker (ad K L f)))
      (by rw [← hg i, h0, map_zero, map_zero])))
    (by rw [hg i, equivMvPolynomial_ι_apply]; exact MvPolynomial.isWeightedHomogeneous_X K _ i)
  choose d hd hgd using hd
  refine ⟨g, d, fun i ↦ ⟨hd i, hgd i, hg i⟩, ?_⟩
  have : MvPolynomial.aeval (R := K) g =
      ((equivMvPolynomial b.dualBasis).symm.trans E.symm).toAlgHom :=
    MvPolynomial.algHom_ext fun i ↦ by simp [g]
  rw [this]
  exact ((equivMvPolynomial b.dualBasis).symm.trans E.symm).bijective

end IsSl2Triple
