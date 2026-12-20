/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Finite
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import TauCeti.Analysis.VonNeumannAlgebra.Projection.Comparison
import TauCeti.Analysis.VonNeumannAlgebra.Projection.SchroederBernstein

/-!
# The halving lemma for properly infinite projections

A projection `p` of a concrete von Neumann algebra `M` is properly infinite
(`VonNeumannAlgebra.IsCentrallyProperlyInfiniteProjection`) when none of its nonzero central
cut-downs is finite. The **halving lemma**
(`VonNeumannAlgebra.IsCentrallyProperlyInfiniteProjection.exists_add_eq`) splits such a `p` as
`p = e + f`, where `e` and `f` are projections of `M` with orthogonal ranges, each Murray–von
Neumann equivalent to `p` in `M`. No countability assumption is made.

Consequently the central notion of proper infiniteness agrees with the C⋆-algebraic one, which
asks for two subprojections with orthogonal ranges, each equivalent to `p`
(`VonNeumannAlgebra.isCentrallyProperlyInfiniteProjection_coe_iff`), and a properly infinite
projection contains a sequence of subprojections with mutually orthogonal ranges, each equivalent
to it (`VonNeumannAlgebra.IsCentrallyProperlyInfiniteProjection.exists_seq`). The converse
direction of the characterization is elementary: if `z * p` is finite for a central projection
`z`, its two subprojections `z * e` and `z * f` equivalent to it are equal to it, and being
orthogonal they vanish.

The proof of the halving lemma is the classical exhaustion argument. Call a projection *halvable*
when it is the join of two projections with orthogonal ranges each equivalent to it. An infinite
projection contains a nonzero halvable one: it contains a sequence `eₙ` of mutually equivalent
nonzero projections with orthogonal ranges (`TauCeti.IsInfiniteProjection.exists_seq`), and the
joins of the `e₂ₙ` and of the `e₂ₙ₊₁` halve the join of all `eₙ`, by the orthogonal additivity of
equivalence (`VonNeumannAlgebra.ProjectionEquivalent.iSup`). By Zorn's lemma take a maximal family
of halvable subprojections of `p` with orthogonal ranges. Its join `E` is halvable, `E = a + b`,
and the remainder `r = p - E` contains no nonzero halvable projection, so it is finite. The
comparison theorem gives a central projection `z` with `z r ≼ z E` and `(1 - z) E ≼ (1 - z) r`.
The second relation makes `(1 - z) E` finite, so its halves vanish and `(1 - z) E = 0`; then
`(1 - z) p = (1 - z) r` is a finite central cut-down of `p`, hence zero. So `z p = p` and `r ≼ E`.
Now `r` is equivalent to some `g ≤ a`, and `p = r + E ∼ g + b ≤ E ≤ p` gives `p ∼ E` by the
Schröder–Bernstein theorem. The halves of `p` are `a` and `b + r`: both are equivalent to `p`,
the second because it lies between `b ∼ p` and `p`.

## Main declarations

* `VonNeumannAlgebra.IsCentrallyProperlyInfiniteProjection.exists_add_eq`: the halving lemma.
* `VonNeumannAlgebra.isCentrallyProperlyInfiniteProjection_coe_iff`: agreement with
  `TauCeti.IsProperlyInfiniteProjection`.
* `VonNeumannAlgebra.IsCentrallyProperlyInfiniteProjection.exists_seq`: a sequence of mutually
  orthogonal subprojections equivalent to a properly infinite projection.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras II*, §6.3.
* M. Takesaki, *Theory of Operator Algebras I*, §V.1.
-/

public section

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}

/-! ### Halvable projections -/

/-- A projection `e` of `M` is halvable when it is the join of two projections of `M` with
orthogonal ranges, each Murray–von Neumann equivalent to `e`. -/
private def IsHalvable (e : M.Projection) : Prop :=
  ∃ a b : M.Projection, (a : H →L[ℂ] H) * b = 0 ∧ a ⊔ b = e ∧
    ProjectionEquivalent M a e ∧ ProjectionEquivalent M b e

/-- The join of a family of halvable projections with mutually orthogonal ranges is halvable: the
joins of their halves halve it. -/
private theorem isHalvable_iSup {ι : Type*} {e : ι → M.Projection}
    (he : Pairwise fun i j ↦ (e i : H →L[ℂ] H) * e j = 0) (h : ∀ i, IsHalvable (e i)) :
    IsHalvable (⨆ i, e i) := by
  choose a b hab habe ha hb using h
  have hae (i : ι) : a i ≤ e i := by
    rw [← habe i]
    exact le_sup_left
  have hbe (i : ι) : b i ≤ e i := by
    rw [← habe i]
    exact le_sup_right
  refine ⟨⨆ i, a i, ⨆ i, b i, ?_, by rw [← iSup_sup_eq, iSup_congr habe],
    .iSup (fun i j hij ↦ Projection.mul_eq_zero_of_le_of_le (hae i) (hae j) (he hij)) he ha,
    .iSup (fun i j hij ↦ Projection.mul_eq_zero_of_le_of_le (hbe i) (hbe j) (he hij)) he hb⟩
  rw [← Projection.le_compl_iff_mul_eq_zero, Projection.compl_iSup]
  refine iSup_le fun i ↦ le_iInf fun j ↦ Projection.le_compl_iff_mul_eq_zero.2 ?_
  rcases eq_or_ne i j with rfl | hij
  · exact hab i
  · exact Projection.mul_eq_zero_of_le_of_le (hae i) (hbe j) (he hij)

/-- A projection of `M` that is not finite has a nonzero halvable subprojection. It contains a
sequence `eₙ` of mutually equivalent nonzero projections with orthogonal ranges, and the joins of
the `e₂ₙ` and of the `e₂ₙ₊₁` halve the join of all `eₙ`. -/
private theorem exists_isHalvable_of_not_isFiniteProjection {r : M.Projection}
    (hr : ¬ M.IsFiniteProjection r) :
    ∃ g : M.Projection, (g : H →L[ℂ] H) ≠ 0 ∧ g ≤ r ∧ IsHalvable g := by
  have hinf : TauCeti.IsInfiniteProjection (⟨r, r.coe_mem⟩ : M.toStarSubalgebra) := by
    by_contra h
    exact hr ((isFiniteProjection_coe_iff _).2 ⟨r.isStarProjection, h⟩)
  obtain ⟨q, hq, hq0, -, f, hf, hfr, horth⟩ := hinf.exists_seq
  have hq' : IsStarProjection (q : H →L[ℂ] H) := hq.map M.toStarSubalgebra.subtype
  have hfq (n : ℕ) : star (f n : H →L[ℂ] H) * f n = q := congrArg Subtype.val (hf n)
  -- The final projections `e n` of the `f n` are projections of `M` equivalent to `q`.
  have hqe (n : ℕ) : ProjectionEquivalent M q ((f n : H →L[ℂ] H) * star (f n : H →L[ℂ] H)) := by
    have h := ProjectionEquivalent.of_isStarProjection_star_mul_self (f n).property
      (by rw [hfq n]; exact hq')
    rwa [hfq n] at h
  let e (n : ℕ) : M.Projection := ⟨_, (hqe n).isStarProjection_right, (hqe n).mem_right⟩
  have hee (m n : ℕ) : ProjectionEquivalent M (e m) (e n) := (hqe m).symm.trans (hqe n)
  have he (m n : ℕ) (hmn : m ≠ n) : (e m : H →L[ℂ] H) * e n = 0 :=
    congrArg Subtype.val (horth hmn)
  have heven : Pairwise fun m n ↦ (e (2 * m) : H →L[ℂ] H) * e (2 * n) = 0 :=
    fun m n hmn ↦ he _ _ (by omega)
  have hodd : Pairwise fun m n ↦ (e (2 * m + 1) : H →L[ℂ] H) * e (2 * n + 1) = 0 :=
    fun m n hmn ↦ he _ _ (by omega)
  refine ⟨⨆ n, e n, fun h ↦ ?_, iSup_le fun n ↦ Projection.coe_le_coe.1 (hfr n),
    ⨆ n, e (2 * n), ⨆ n, e (2 * n + 1), ?_, ?_,
    .iSup heven (fun m n ↦ he m n) fun n ↦ hee _ _,
    .iSup hodd (fun m n ↦ he m n) fun n ↦ hee _ _⟩
  · -- The join contains `e 0`, which is equivalent to `q ≠ 0`.
    have h0 : (e 0 : H →L[ℂ] H) = 0 := by
      rw [← Projection.le_iff_mul_eq_left.1 (le_iSup e 0), h, mul_zero]
    exact hq0 (Subtype.ext ((hqe 0).eq_zero_iff.2 h0))
  · rw [← Projection.le_compl_iff_mul_eq_zero, Projection.compl_iSup]
    exact iSup_le fun m ↦ le_iInf fun n ↦
      Projection.le_compl_iff_mul_eq_zero.2 (he _ _ (by omega))
  · refine le_antisymm (sup_le (iSup_le fun n ↦ le_iSup e _) (iSup_le fun n ↦ le_iSup e _))
      (iSup_le fun n ↦ ?_)
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact le_sup_of_le_left (le_iSup (fun k ↦ e (2 * k)) k)
    · exact le_sup_of_le_right (le_iSup (fun k ↦ e (2 * k + 1)) k)

/-- A finite central cut-down of a halvable projection vanishes: it is equivalent to the cut-down
of either half, which lies under it. -/
private theorem IsHalvable.mul_left_eq_zero {E : M.Projection} (hE : IsHalvable E)
    {w : H →L[ℂ] H} (hw : M.IsCentralProjection w) (hfin : M.IsFiniteProjection (w * E)) :
    w * (E : H →L[ℂ] H) = 0 := by
  obtain ⟨a, b, hab, habE, haE, hbE⟩ := hE
  have hab' : (a : H →L[ℂ] H) + b = E := by rw [← Projection.coe_sup_of_mul_eq_zero hab, habE]
  have hle : w * (a : H →L[ℂ] H) ≤ w * E := by
    rw [← sub_nonneg, ← mul_sub, ← hab', add_sub_cancel_left]
    exact Commute.mul_nonneg hw.isStarProjection.nonneg b.isStarProjection.nonneg
      (hw.commute b.coe_mem)
  have hwa := hfin.eq_of_projectionEquivalent (haE.mul_left hw).symm hle
  have hwb : w * (b : H →L[ℂ] H) = 0 := by
    rw [← add_sub_cancel_left (a : H →L[ℂ] H) b, hab', mul_sub, hwa, sub_self]
  exact (hbE.mul_left hw).eq_zero_iff.1 hwb

/-- Every projection `P` of `M` is the sum `R + E` of a finite projection `R` and a halvable
projection `E` with orthogonal ranges. Here `E` is the join of a maximal set of halvable
subprojections of `P` with mutually orthogonal ranges, so that `R = P - E` has no nonzero halvable
subprojection. -/
private theorem exists_isHalvable_isFiniteProjection_add (P : M.Projection) :
    ∃ E R : M.Projection, (R : H →L[ℂ] H) * E = 0 ∧ (R : H →L[ℂ] H) + E = P ∧ IsHalvable E ∧
      M.IsFiniteProjection R := by
  obtain ⟨S, hSmax⟩ := zorn_subset
    {S : Set M.Projection | S.Pairwise (fun a b ↦ (a : H →L[ℂ] H) * b = 0) ∧
      ∀ e ∈ S, e ≤ P ∧ IsHalvable e}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨(Set.pairwise_sUnion hchain.directedOn).2 fun s hs ↦ (hc hs).1,
      fun e ⟨s, hs, hes⟩ ↦ (hc hs).2 e hes⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  obtain ⟨hSorth, hS⟩ := hSmax.prop
  set E : M.Projection := ⨆ e : S, (e : M.Projection)
  have hSE (e : M.Projection) (he : e ∈ S) : e ≤ E :=
    le_iSup (fun e : S ↦ (e : M.Projection)) ⟨e, he⟩
  have hEP : E ≤ P := iSup_le fun e ↦ (hS e e.property).1
  let R : M.Projection := ⟨P - E,
    (E.isStarProjection.le_iff_isStarProjection_sub P.isStarProjection).1
      (Projection.coe_le_coe.2 hEP), sub_mem P.coe_mem E.coe_mem⟩
  have hR : (R : H →L[ℂ] H) = P - E := rfl
  have hRE : (R : H →L[ℂ] H) * E = 0 := by
    rw [hR, sub_mul, Projection.le_iff_mul_eq_right.1 hEP, E.mul_self, sub_self]
  have hER : (E : H →L[ℂ] H) * R = 0 := by
    simpa only [star_mul, Projection.star_coe, star_zero] using congrArg star hRE
  have hRP : R ≤ P := Projection.coe_le_coe.1 <| by
    rw [hR]
    exact sub_le_self _ E.isStarProjection.nonneg
  refine ⟨E, R, hRE, by rw [hR, sub_add_cancel],
    isHalvable_iSup (fun i j hij ↦ hSorth i.property j.property (Subtype.coe_ne_coe.2 hij))
      fun e ↦ (hS e e.property).2, ?_⟩
  -- If `R` were not finite, a nonzero halvable subprojection of `R` could join `S`.
  by_contra hRinf
  obtain ⟨g, hg0, hgR, hg⟩ := exists_isHalvable_of_not_isFiniteProjection hRinf
  have hgS : g ∈ S := by
    refine hSmax.2 ⟨hSorth.insert fun e he _ ↦ ⟨?_, ?_⟩, ?_⟩ (Set.subset_insert g S)
      (Set.mem_insert g S)
    · exact Projection.mul_eq_zero_of_le_of_le hgR (hSE e he) hRE
    · exact Projection.mul_eq_zero_of_le_of_le (hSE e he) hgR hER
    · rintro e (rfl | he)
      exacts [⟨hgR.trans hRP, hg⟩, hS e he]
  refine hg0 ?_
  rw [← Projection.le_iff_mul_eq_left.1 (hSE g hgS)]
  exact Projection.mul_eq_zero_of_le_of_le hgR le_rfl hRE

/-- A halvable projection `E` absorbs an orthogonal projection `R ≼ E`: then `R + E` is the sum of
two projections with orthogonal ranges, each equivalent to `R + E`. If `E = a ⊔ b` is the
halving, `R` is equivalent to some `g ≤ a`, so `R + E ∼ g + b ≤ E ≤ R + E` gives `R + E ∼ E` by the
Schröder–Bernstein theorem, and the halves of `R + E` are `a` and `b + R`. -/
private theorem IsHalvable.exists_add_eq_add {E R : M.Projection} (hE : IsHalvable E)
    (hRE : (R : H →L[ℂ] H) * E = 0) (hRE' : ProjectionSubequivalent M R E) :
    ∃ e f, e * f = 0 ∧ e + f = (R : H →L[ℂ] H) + E ∧
      ProjectionEquivalent M ((R : H →L[ℂ] H) + E) e ∧
      ProjectionEquivalent M ((R : H →L[ℂ] H) + E) f := by
  obtain ⟨a, b, hab, habE, haE, hbE⟩ := hE
  have hER : (E : H →L[ℂ] H) * R = 0 := by
    simpa only [star_mul, Projection.star_coe, star_zero] using congrArg star hRE
  have hab' : (a : H →L[ℂ] H) + b = E := by rw [← Projection.coe_sup_of_mul_eq_zero hab, habE]
  obtain ⟨-, -, g, hga, hRg⟩ := projectionSubequivalent_iff_exists_projectionEquivalent.1
    (hRE'.trans haE.symm.projectionSubequivalent)
  have hgb : g * b = 0 := by
    rw [← (hRg.isStarProjection_right.le_iff_mul_eq_left a.isStarProjection).1 hga, mul_assoc,
      hab, mul_zero]
  have hRE_proj : IsStarProjection ((R : H →L[ℂ] H) + E) :=
    R.isStarProjection.add E.isStarProjection hRE
  have hPE : ProjectionEquivalent M ((R : H →L[ℂ] H) + E) E := by
    refine ProjectionSubequivalent.antisymm
      (projectionSubequivalent_iff_exists_projectionEquivalent.2
        ⟨E.isStarProjection, E.coe_mem, g + b, ?_, hRg.add hRE hgb hbE.symm⟩)
      (projectionSubequivalent_of_le E.isStarProjection E.coe_mem hRE_proj
        (add_mem R.coe_mem E.coe_mem) (le_add_of_nonneg_left R.isStarProjection.nonneg))
    rw [← hab']
    exact add_le_add_left hga _
  have haR := Projection.mul_eq_zero_of_le_of_le (habE ▸ le_sup_left : a ≤ E) le_rfl hER
  have hbR := Projection.mul_eq_zero_of_le_of_le (habE ▸ le_sup_right : b ≤ E) le_rfl hER
  refine ⟨a, b + R, by rw [mul_add, hab, haR, add_zero], by rw [← add_assoc, hab', add_comm],
    hPE.trans haE.symm, (hPE.trans hbE.symm).of_le_of_le
      (b.isStarProjection.add R.isStarProjection hbR) (add_mem b.coe_mem R.coe_mem)
      (le_add_of_nonneg_right R.isStarProjection.nonneg) ?_⟩
  rw [← sub_nonneg, ← hab']
  convert a.isStarProjection.nonneg using 1
  abel

/-! ### The halving lemma -/

/-- **The halving lemma.** A properly infinite projection `p` of `M` is the sum of two projections
`e` and `f` with orthogonal ranges, each Murray–von Neumann equivalent to `p` in `M`. -/
theorem IsCentrallyProperlyInfiniteProjection.exists_add_eq
    (hp : M.IsCentrallyProperlyInfiniteProjection p) :
    ∃ e f, e * f = 0 ∧ e + f = p ∧ ProjectionEquivalent M p e ∧ ProjectionEquivalent M p f := by
  obtain ⟨P, rfl⟩ : ∃ P : M.Projection, (P : H →L[ℂ] H) = p :=
    ⟨⟨p, hp.isStarProjection, hp.mem⟩, rfl⟩
  obtain ⟨E, R, hRE, hPRE, hE, hRfin⟩ := exists_isHalvable_isFiniteProjection_add P
  have hER : (E : H →L[ℂ] H) * R = 0 := by
    simpa only [star_mul, Projection.star_coe, star_zero] using congrArg star hRE
  have hEP : E ≤ P :=
    Projection.le_iff_mul_eq_right.2 (by rw [← hPRE, add_mul, hRE, E.mul_self, zero_add])
  have hRP : R ≤ P :=
    Projection.le_iff_mul_eq_right.2 (by rw [← hPRE, add_mul, R.mul_self, hER, add_zero])
  -- Compare `R` with `E`: `z R ≼ z E` and `(1 - z) E ≼ (1 - z) R` for a central `z`.
  obtain ⟨z, hz, hzRE, hzER⟩ := exists_isCentralProjection_projectionSubequivalent R E
  have hzc := hz.one_sub
  -- `(1 - z) E` is finite, as `(1 - z) E ≼ (1 - z) R`, so it vanishes; then `(1 - z) P = (1 - z) R`
  -- is a finite central cut-down of `P`, hence zero, so `z` fixes every subprojection of `P`.
  have hwE := hE.mul_left_eq_zero hzc ((hRfin.mul_left hzc).of_projectionSubequivalent hzER)
  have hzP : z * P = (P : H →L[ℂ] H) := by
    have hwP : (1 - z) * (P : H →L[ℂ] H) = (1 - z) * R := by rw [← hPRE, mul_add, hwE, add_zero]
    have h0 := hp.mul_left_eq_zero hzc (by rw [hwP]; exact hRfin.mul_left hzc)
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h0
  have hzx {x : M.Projection} (hx : x ≤ P) : z * (x : H →L[ℂ] H) = x := by
    rw [← Projection.le_iff_mul_eq_right.1 hx, ← mul_assoc, hzP]
  -- Hence `R ≼ E`, and the halving of `E` absorbs `R`.
  rw [hzx hRP, hzx hEP] at hzRE
  rw [← hPRE]
  exact hE.exists_add_eq_add hRE hzRE

/-- A projection of `M` is properly infinite exactly when it is a properly infinite projection
(`TauCeti.IsProperlyInfiniteProjection`) of the C⋆-algebra `M`: it contains two subprojections with
orthogonal ranges, each Murray–von Neumann equivalent to it in `M`. -/
theorem isCentrallyProperlyInfiniteProjection_coe_iff (p : M.toStarSubalgebra) :
    M.IsCentrallyProperlyInfiniteProjection p ↔ TauCeti.IsProperlyInfiniteProjection p := by
  refine ⟨fun hp ↦ TauCeti.isProperlyInfiniteProjection_iff.2 ?_, fun h ↦ ?_⟩
  · obtain ⟨e, f, hef, hefp, hpe, hpf⟩ := hp.exists_add_eq
    have hep : e ≤ p := by
      rw [← hefp]
      exact le_add_of_nonneg_right hpf.isStarProjection_right.nonneg
    have hfp : f ≤ p := by
      rw [← hefp]
      exact le_add_of_nonneg_left hpe.isStarProjection_right.nonneg
    obtain ⟨v, hvM, -, hvp, hve⟩ := projectionEquivalent_iff.1 hpe
    obtain ⟨w, hwM, -, hwp, hwf⟩ := projectionEquivalent_iff.1 hpf
    refine ⟨⟨Subtype.ext hp.isStarProjection.isIdempotentElem.eq,
      Subtype.ext hp.isStarProjection.isSelfAdjoint.star_eq⟩, ⟨v, hvM⟩, ⟨w, hwM⟩, Subtype.ext hvp,
      Subtype.ext hwp, Subtype.coe_le_coe.1 (by simpa [hve] using hep),
      Subtype.coe_le_coe.1 (by simpa [hwf] using hfp), Subtype.ext (by simpa [hve, hwf] using hef)⟩
  · obtain ⟨hpp, v, w, hv, hw, hvp, hwp, hvw⟩ := TauCeti.isProperlyInfiniteProjection_iff.1 h
    have hp : IsStarProjection (p : H →L[ℂ] H) := hpp.map M.toStarSubalgebra.subtype
    refine isCentrallyProperlyInfiniteProjection_iff.2 ⟨hp, p.property, fun z hz hzp ↦ ?_⟩
    -- Each `z u u⋆` with `u⋆ u = p` and `u u⋆ ≤ p` is a subprojection of the finite projection
    -- `z p` equivalent to it, hence equal to it.
    have key (u : M.toStarSubalgebra) (hu : star u * u = p) (hup : u * star u ≤ p) :
        z * ((u : H →L[ℂ] H) * star (u : H →L[ℂ] H)) = z * p := by
      have hu' : star (u : H →L[ℂ] H) * u = p := congrArg Subtype.val hu
      have h := ProjectionEquivalent.of_isStarProjection_star_mul_self u.property
        (by rw [hu']; exact hp)
      rw [hu'] at h
      refine hzp.eq_of_projectionEquivalent (h.mul_left hz) ?_
      rw [← sub_nonneg, ← mul_sub]
      exact Commute.mul_nonneg hz.isStarProjection.nonneg
        (sub_nonneg.2 (Subtype.coe_le_coe.2 hup)) (hz.commute (sub_mem p.property h.mem_right))
    have hvw' : (v : H →L[ℂ] H) * star (v : H →L[ℂ] H) * ((w : H →L[ℂ] H) * star (w : H →L[ℂ] H))
        = 0 := congrArg Subtype.val hvw
    have heM : (v : H →L[ℂ] H) * star (v : H →L[ℂ] H) ∈ M :=
      mul_mem v.property (star_mem v.property)
    have hzp' : IsStarProjection (z * p) := hz.isStarProjection.mul hp (hz.commute p.property)
    have hke := key v hv hvp
    have hkf := key w hw hwp
    generalize (v : H →L[ℂ] H) * star (v : H →L[ℂ] H) = e at hvw' heM hke
    generalize (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = f at hvw' hkf
    -- As `z p = z e = z f` and `e f = 0`, `z p = (z p) (z p) = 0`.
    calc z * (p : H →L[ℂ] H) = z * p * (z * p) := hzp'.isIdempotentElem.eq.symm
      _ = z * e * (z * f) := congrArg₂ (· * ·) hke.symm hkf.symm
      _ = z * z * (e * f) := by
        rw [mul_assoc, ← mul_assoc e z f, ← (hz.commute heM).eq]
        simp only [mul_assoc]
      _ = 0 := by rw [hvw', mul_zero]

/-- A properly infinite projection `p` of `M` contains a sequence of subprojections with mutually
orthogonal ranges, each Murray–von Neumann equivalent to `p` in `M`. -/
theorem IsCentrallyProperlyInfiniteProjection.exists_seq
    (hp : M.IsCentrallyProperlyInfiniteProjection p) :
    ∃ e : ℕ → H →L[ℂ] H, (∀ n, e n ≤ p) ∧ (∀ n, ProjectionEquivalent M p (e n)) ∧
      Pairwise fun m n ↦ e m * e n = 0 := by
  obtain ⟨f, hf, hfp, horth⟩ :=
    ((isCentrallyProperlyInfiniteProjection_coe_iff ⟨p, hp.mem⟩).1 hp).exists_seq
  have hfp' (n : ℕ) : star (f n : H →L[ℂ] H) * f n = p := congrArg Subtype.val (hf n)
  refine ⟨fun n ↦ (f n : H →L[ℂ] H) * star (f n : H →L[ℂ] H), fun n ↦ Subtype.coe_le_coe.2 (hfp n),
    fun n ↦ ?_, fun m n hmn ↦ congrArg Subtype.val (horth hmn)⟩
  have h := ProjectionEquivalent.of_isStarProjection_star_mul_self (f n).property
    (by rw [hfp' n]; exact hp.isStarProjection)
  rwa [hfp' n] at h

end VonNeumannAlgebra
