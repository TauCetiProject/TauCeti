/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.CyclicClosure
import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence

/-!
# Conjugacy of maximal tori

Over an algebraically closed field `k`, any two maximal tori of an affine group `G` of finite type
are conjugate by a rational point (Milne, Theorem 17.10). The group may be disconnected and
nonreduced. Applied to a closed subgroup
`B` of `G`, which is again such a group, this says that two maximal tori of `G` contained in `B`
are conjugate by a rational point of `B`.

The argument is Milne's. A maximal torus `T` lies in a Borel subgroup `B`
(`TauCeti.HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le`), any two Borel subgroups are
conjugate (`TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_conjugate_eq`), and a maximal torus of
`G` contained in `B` is a maximal torus of `B` (`TauCeti.HopfIdeal.IsMaximalTorus.map_of_le`).
The maximal tori of the smooth connected solvable group `B` are conjugate by a rational point of `B`
(`TauCeti.HopfIdeal.IsMaximalTorus.exists_eq_conjugate`).

Conjugacy inside a closed subgroup is transported back to `G` by
`TauCeti.HopfIdeal.exists_mem_quotientPointsSubgroup_conjugate_eq_of_map`. The normalizer
adjustment follows the formal proof of
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_mem_quotientPointsSubgroup_conjugate_mul_eq`.

Two consequences describe the rational points `N_G(T)(k)` of the normalizer of a maximal torus
`T`: the rational points fixing the Hopf ideal of `T` under conjugation, that is, its stabilizer
for the action `TauCeti.HopfIdeal.instMulAction`.

* `N_G(T)(k)` permutes transitively the Borel subgroups that contain `T`.
* For a closed subgroup `B`, for example a Borel subgroup, `N_G(T)(k)` permutes transitively the
  cosets `gB(k)` in `G(k)/B(k)` fixed by `T`. The coset `gB` is fixed by `T` exactly when
  `g⁻¹Tg ⊆ B` (`CommHopfAlgCat.smul_comp_representedQuotientProjection_eq_iff_conjugate_le`), and
  over an algebraically closed field the rational points of a scheme representing `G/B` are the
  cosets `G(k)/B(k)` (`CommHopfAlgCat.representedQuotientRationalPointsEquiv`).

The normalizer also controls the conjugacy of the points of `T`: if `S` and `g S g⁻¹` are sets of
points of `T`, then conjugation by `g` agrees on `S` with conjugation by a point of the normalizer,
because `T` and `g T g⁻¹` are maximal tori of the centralizer of `g S g⁻¹`. A nonzero power of every
semisimple point of `G` is conjugate to a point of `T`, because the powers of a neat semisimple
point are dense in a torus.

That the `T`-fixed cosets correspond bijectively to the Borel subgroups containing `T` needs
`N_G(B) = B` (Milne, Theorem 17.48) and is not proved here. For smooth connected groups, the
equality `N_G(B) = B` on rational points is
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_self_iff_of_smooth_of_connectedSpace`.

Coordinate rings reverse arrows: a closed subgroup is cut out by a Hopf ideal, a larger subgroup
has a smaller ideal, and `I.conjugate g` cuts out `g T g⁻¹` when `I` cuts out `T`.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus.exists_conjugate_eq`: any two maximal tori are conjugate.
* `TauCeti.HopfIdeal.IsMaximalTorus.le_of_isNormal`: a maximal torus contains every normal torus.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_quotientPointsSubgroup_conjugate_eq`: two maximal
  tori of `G` inside a closed subgroup are conjugate by one of its rational points.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le_of_le`: if a closed subgroup `P`
  contains a Borel subgroup of `G`, then every maximal torus of `G` contained in `P` lies in a Borel
  subgroup of `G` contained in `P`.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.
    exists_mem_quotientPointsSubgroup_conjugate_eq_and_conjugate_eq`: pairs of a Borel subgroup and
  a maximal torus in it are conjugate, by a point of any closed subgroup containing both.
* `TauCeti.HopfIdeal.IsMaximalTorus.isMaximalTorus_iff_exists_eq_conjugate`: the maximal tori are
  exactly the conjugates of any one of them.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_conjugate_eq`: the normalizer of a
  maximal torus permutes transitively the Borel subgroups containing it.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_isBorelCandidate_le_and_conjugate_eq`: two
  smooth connected solvable subgroups containing `T` can be enlarged, inside a closed subgroup `Q`
  containing both and in which `T` is a maximal torus, to subgroups conjugate by a point of `Q`
  normalizing `T`.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_smul_mk_eq`: the normalizer of a
  maximal torus `T` permutes transitively the cosets of a closed subgroup fixed by `T`.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_forall_mul_mul_inv_eq`: conjugate sets of
  points of a maximal torus are conjugate under its normalizer.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mul_pow_mul_inv_mem`: a nonzero power of a semisimple
  point is conjugate into a given maximal torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d) and Theorem 17.10.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Corollary 11.3.
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B C I J : HopfIdeal k H}

omit [IsAlgClosed k] in
/-- The maximal tori of `G` contained in a Borel subgroup are conjugate: they are maximal tori of
the connected solvable Borel subgroup, where the decomposition theorem applies. -/
private theorem IsBorelOverAlgClosed.exists_conjugate_eq_of_isMaximalTorus
    (hB : IsBorelOverAlgClosed k H B) (hI : IsMaximalTorus k H.obj I)
    (hJ : IsMaximalTorus k H.obj J) (hBI : B ≤ I) (hBJ : B ≤ J) :
    ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k H B).mp hB).1
  have hB' := ((isBorelOverAlgClosed_iff k H B).mp hB).2.prop
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace hB'.geometricallyConnected
  have := hB'.geometricallySolvable.isSolvable
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H B) :=
    isReduced_of_smoothCommHopfAlgProperty hB'.smooth
  obtain ⟨b, -, hb⟩ := (hI.map_of_le hBI).exists_eq_conjugate (hJ.map_of_le hBJ)
  exact (exists_mem_quotientPointsSubgroup_conjugate_eq_of_map hBI hBJ ⟨b, hb.symm⟩).imp
    fun _ h ↦ h.2

/-- **Conjugacy of maximal tori** (Milne, Theorem 17.10). Over an algebraically closed field,
any two maximal tori of an affine group of finite type are conjugate by a rational point. The group
need not be connected or reduced. -/
theorem IsMaximalTorus.exists_conjugate_eq (hI : IsMaximalTorus k H.obj I)
    (hJ : IsMaximalTorus k H.obj J) : ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J := by
  obtain ⟨B, hBI, hB⟩ := hI.exists_isBorelOverAlgClosed_le
  obtain ⟨C, hCJ, hC⟩ := hJ.exists_isBorelOverAlgClosed_le
  obtain ⟨g, rfl⟩ := hB.exists_conjugate_eq hC
  -- `g⁻¹ J g` is a maximal torus in `B`, as `J` is one in `g B g⁻¹`.
  have hBJ : B ≤ J.conjugate g⁻¹ := (conjugate_le_iff_le_conjugate_inv B J g).mp hCJ
  obtain ⟨b, hb⟩ := hB.exists_conjugate_eq_of_isMaximalTorus hI (hJ.conjugate g⁻¹) hBI hBJ
  exact ⟨g * b, by rw [conjugate_mul, hb, conjugate_conjugate_inv]⟩

/-- **A normal torus lies in every maximal torus.** Over an algebraically closed field, let `I` cut
out a maximal torus of an affine group of finite type and `J` a torus which is a normal subgroup,
for example a central torus. Then the maximal torus contains it, which reads `I ≤ J` for Hopf
ideals. -/
theorem IsMaximalTorus.le_of_isNormal (hI : IsMaximalTorus k H.obj I)
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) (hn : J.IsNormal) :
    I ≤ J := by
  obtain ⟨L, hLJ, hL⟩ := exists_isMaximalTorus_le H hJ
  obtain ⟨g, rfl⟩ := hL.exists_conjugate_eq hI
  exact (conjugate_le_iff_le_conjugate_inv L J g).mpr (hLJ.trans (hn.le_conjugate g⁻¹))

/-- **Maximal tori in a closed subgroup are conjugate by one of its points.** Over an
algebraically closed field, two maximal tori of `G` contained in a closed
subgroup `B`, for example a Borel subgroup, are conjugate by a rational point of `B`. In Hopf ideal
order, `B ≤ I` says that the subgroup cut out by `B` contains the torus cut out by `I`. -/
theorem IsMaximalTorus.exists_mem_quotientPointsSubgroup_conjugate_eq
    (hI : IsMaximalTorus k H.obj I) (hJ : IsMaximalTorus k H.obj J) (hBI : B ≤ I) (hBJ : B ≤ J) :
    ∃ b ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k),
      I.conjugate b = J := by
  exact exists_mem_quotientPointsSubgroup_conjugate_eq_of_map hBI hBJ
    ((hI.map_of_le hBI).exists_conjugate_eq (hJ.map_of_le hBJ))

omit [IsAlgClosed k] in
/-- **Maximal tori and Borel subgroups in a closed subgroup.** Let `P` be a closed subgroup of an
affine group of finite type over an algebraically closed field, and suppose that `P` contains a
Borel subgroup `C` and a maximal torus `T` of the group. Then `T` is contained in a Borel subgroup
of the group that is contained in `P`. In Hopf ideal order, these inclusions read `P ≤ B ≤ T`. -/
theorem IsMaximalTorus.exists_isBorelOverAlgClosed_le_of_le {P T : HopfIdeal k H}
    (hT : IsMaximalTorus k H.obj T) (hPT : P ≤ T) (hC : IsBorelOverAlgClosed k H C) (hPC : P ≤ C) :
    ∃ B : HopfIdeal k H, P ≤ B ∧ B ≤ T ∧ IsBorelOverAlgClosed k H B := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k H C).mp hC).1
  obtain ⟨S, hCS, hS⟩ := hC.exists_isMaximalTorus_ge
  obtain ⟨g, hg, rfl⟩ := hS.exists_mem_quotientPointsSubgroup_conjugate_eq hT (hPC.trans hCS) hPT
  exact ⟨C.conjugate g, (conjugate_eq_self_of_mem_quotientPointsSubgroup P hg).ge.trans
    (conjugate_mono g hPC), conjugate_mono g hCS, hC.conjugate g⟩

omit [IsAlgClosed k] in
/-- **Conjugacy of Borel pairs.** Let `T ⊆ B` and `T' ⊆ B'` be maximal tori in Borel subgroups of
an affine group of finite type over an algebraically closed field. If `B` and `B'` lie in a closed
subgroup `S`, then a rational point of `S` conjugates `B` to `B'` and `T` to `T'`. For `S` the whole
group, cut out by `⊥`, this says that all pairs `(B, T)` are conjugate. -/
theorem IsBorelOverAlgClosed.exists_mem_quotientPointsSubgroup_conjugate_eq_and_conjugate_eq
    {S : HopfIdeal k H} (hB : IsBorelOverAlgClosed k H B) (hC : IsBorelOverAlgClosed k H C)
    (hSB : S ≤ B) (hSC : S ≤ C) (hI : IsMaximalTorus k H.obj I) (hJ : IsMaximalTorus k H.obj J)
    (hBI : B ≤ I) (hCJ : C ≤ J) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj S (CommAlgCat.of k k),
      B.conjugate g = C ∧ I.conjugate g = J := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k H B).mp hB).1
  obtain ⟨g, hg, rfl⟩ := hB.exists_mem_quotientPointsSubgroup_conjugate_eq hC hSB hSC
  -- `g T g⁻¹` and `T'` are maximal tori of `B'`, conjugate by one of its points `b`.
  obtain ⟨b, hb, hbJ⟩ := (hI.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq hJ
    (conjugate_mono g hBI) hCJ
  exact ⟨b * g, mul_mem (CommHopfAlgCat.quotientPointsSubgroup_antitone _ _ hSC hb) hg,
    by rw [conjugate_mul, conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb],
    by rw [conjugate_mul, hbJ]⟩

/-- **The maximal tori are exactly the conjugates of any one of them.** Over an algebraically
closed field, once `I` cuts out a maximal torus of an affine group of finite
type, a Hopf ideal cuts out a maximal torus exactly when it is a conjugate of `I` by a rational
point. -/
theorem IsMaximalTorus.isMaximalTorus_iff_exists_eq_conjugate (hI : IsMaximalTorus k H.obj I)
    (J : HopfIdeal k H) :
    IsMaximalTorus k H.obj J ↔ ∃ g : WithConv (H →ₐ[k] k), J = I.conjugate g :=
  ⟨fun hJ ↦ (hI.exists_conjugate_eq hJ).imp fun _ hg ↦ hg.symm,
    fun ⟨g, hg⟩ ↦ hg ▸ hI.conjugate g⟩

omit [IsAlgClosed k] in
/-- **The normalizer of a maximal torus permutes transitively the Borel subgroups containing it.**
Over an algebraically closed field, let `I` cut out a maximal torus `T` and
let `B` and `C` be Borel subgroups containing `T`. Then there exists a rational point `n` of the
normalizer of `T`, that is, a point fixing `I` under conjugation, with `n B n⁻¹ = C`. -/
theorem IsMaximalTorus.exists_mem_stabilizer_conjugate_eq (hI : IsMaximalTorus k H.obj I)
    (hB : IsBorelOverAlgClosed k H B) (hC : IsBorelOverAlgClosed k H C) (hBI : B ≤ I)
    (hCI : C ≤ I) :
    ∃ n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I, B.conjugate n = C := by
  obtain ⟨n, -, hnB, hnI⟩ :=
    hB.exists_mem_quotientPointsSubgroup_conjugate_eq_and_conjugate_eq hC bot_le bot_le hI hI hBI
      hCI
  exact ⟨n, by rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, hnI], hnB⟩

/-- **Smooth connected solvable subgroups around a maximal torus are conjugate up to enlargement.**
Over an algebraically closed field, let `T` be a maximal torus of the closed subgroup `Q` of `G`,
and let `C₁` and `C₂` be two smooth connected solvable subgroups of `Q` containing `T`. They can be
enlarged inside `Q` to such subgroups `B₁` and `B₂` which are conjugate by a rational point of `Q`
normalizing `T`. The torus `T` need not be maximal in `G`; if it is, then it is maximal in `Q` by
`IsMaximalTorus.map_of_le`. In Hopf ideal order, `Q ≤ B₁ ≤ C₁` says that `B₁` lies between `C₁` and
`Q`. -/
theorem IsMaximalTorus.exists_isBorelCandidate_le_and_conjugate_eq
    {Q C₁ C₂ : HopfIdeal k H}
    (hI : IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient H Q).obj
      (I.map (Bialgebra.Quotient.mkBialgHom Q.toIdeal)))
    (h₁ : IsBorelCandidate k H C₁) (h₂ : IsBorelCandidate k H C₂)
    (hQ₁ : Q ≤ C₁) (hQ₂ : Q ≤ C₂) (h₁I : C₁ ≤ I) (h₂I : C₂ ≤ I) :
    ∃ B₁ B₂ : HopfIdeal k H, IsBorelCandidate k H B₁ ∧ IsBorelCandidate k H B₂ ∧
      Q ≤ B₁ ∧ B₁ ≤ C₁ ∧ Q ≤ B₂ ∧ B₂ ≤ C₂ ∧ ∃ n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I,
        n ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k) ∧
          B₁.conjugate n = B₂ := by
  let q := FiniteTypeCommHopfAlgCat.mkQuotient H Q
  let π := Bialgebra.Quotient.mkBialgHom (R := k) Q.toIdeal
  have hq : Function.Surjective π := CommHopfAlgCat.mkQuotient_surjective _ _
  -- Enlarge the images of `C₁` and `C₂` to Borel subgroups of `Q`.
  have key {C : HopfIdeal k H} (hC : IsBorelCandidate k H C) (hQC : Q ≤ C) (hCI : C ≤ I) :
      ∃ B : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H Q),
        IsBorelOverAlgClosed k _ B ∧ B ≤ I.map π ∧ B.comapOfSurjective π hq ≤ C ∧
          IsBorelCandidate k H (B.comapOfSurjective π hq) := by
    have hC' : IsBorelCandidate k (FiniteTypeCommHopfAlgCat.quotient H Q) (C.map π) := by
      refine (isBorelCandidate_comapOfSurjective_iff q hq _).mp ?_
      convert hC using 1
      exact comapOfSurjective_map_mkBialgHom hQC
    obtain ⟨B, hBC, hB⟩ := exists_minimal_isBorelCandidate_le _ hC'
    refine ⟨B, (isBorelOverAlgClosed_iff ..).mpr ⟨inferInstance, hB⟩, hBC.trans (map_mono _ hCI),
      ?_, (isBorelCandidate_comapOfSurjective_iff q hq B).mpr hB.prop⟩
    exact (comapOfSurjective_mono π hq hBC).trans (comapOfSurjective_map_mkBialgHom hQC).le
  obtain ⟨B₁, hB₁, hB₁I, hBC₁, hc₁⟩ := key h₁ hQ₁ h₁I
  obtain ⟨B₂, hB₂, hB₂I, hBC₂, hc₂⟩ := key h₂ hQ₂ h₂I
  obtain ⟨n, hn, hnB⟩ := hI.exists_mem_stabilizer_conjugate_eq hB₁ hB₂ hB₁I hB₂I
  refine ⟨_, _, hc₁, hc₂, CommHopfAlgCat.le_comapOfSurjective_mkQuotient B₁, hBC₁,
    CommHopfAlgCat.le_comapOfSurjective_mkQuotient B₂, hBC₂,
    CommHopfAlgCat.quotientPointsHom H.obj Q (.of k k) n, ?_,
    CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H.obj Q (.of k k) n, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate] at hn ⊢
    have h := congrArg (fun L ↦ comapOfSurjective L π hq) hn
    rw [← conjugate_comapOfSurjective, comapOfSurjective_map_mkBialgHom (hQ₁.trans h₁I)] at h
    rwa [CommHopfAlgCat.quotientPointsHom_apply]
  · rw [← hnB, CommHopfAlgCat.quotientPointsHom_apply]
    exact conjugate_comapOfSurjective ..

/-- **The normalizer of a maximal torus permutes transitively the fixed cosets.** Over an
algebraically closed field, let `I` cut out a maximal torus `T` of `G`, and
let `B` be a closed subgroup, for example a Borel subgroup. The coset `gB(k)` is fixed by `T`
exactly when `g⁻¹ T g ⊆ B`, which in Hopf ideal order is `B.conjugate g ≤ I`. Any two such cosets
in `G(k) ⧸ B(k)` are carried onto each other by a rational point of the normalizer of `T`, a point
fixing `I` under conjugation. -/
theorem IsMaximalTorus.exists_mem_stabilizer_smul_mk_eq
    (hI : IsMaximalTorus k H.obj I) {g₁ g₂ : WithConv (H →ₐ[k] k)}
    (h₁ : B.conjugate g₁ ≤ I) (h₂ : B.conjugate g₂ ≤ I) :
    ∃ n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I,
      n • (QuotientGroup.mk g₁ : WithConv (H →ₐ[k] k) ⧸
          CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k)) =
        QuotientGroup.mk g₂ := by
  -- `g₁⁻¹ T g₁` and `g₂⁻¹ T g₂` are maximal tori of `B`, conjugate by one of its points `b`.
  have hB₁ : B ≤ I.conjugate g₁⁻¹ := (conjugate_le_iff_le_conjugate_inv B I g₁).mp h₁
  have hB₂ : B ≤ I.conjugate g₂⁻¹ := (conjugate_le_iff_le_conjugate_inv B I g₂).mp h₂
  obtain ⟨b, hb, hbI⟩ := (hI.conjugate g₁⁻¹).exists_mem_quotientPointsSubgroup_conjugate_eq
    (hI.conjugate g₂⁻¹) hB₁ hB₂
  refine ⟨g₂ * b * g₁⁻¹, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, conjugate_mul, conjugate_mul, hbI,
      conjugate_conjugate_inv]
  · rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right,
      QuotientGroup.mk_mul_of_mem _ hb]

/-- **The normalizer of a maximal torus controls the conjugacy of its points.** Let `T` be a maximal
torus over an algebraically closed field and let `S` be a set of points of `T`. If `g S g⁻¹` is also
contained in `T`, then conjugation by `g` agrees on `S` with conjugation by a rational point of the
normalizer of `T`. -/
theorem IsMaximalTorus.exists_mem_stabilizer_forall_mul_mul_inv_eq
    (hI : IsMaximalTorus k H.obj I) {S : Set (WithConv (H →ₐ[k] k))} {g : WithConv (H →ₐ[k] k)}
    (hS : S ⊆ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k))
    (hgS : ∀ s ∈ S,
      g * s * g⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) :
    ∃ n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I, ∀ s ∈ S,
      n * s * n⁻¹ = g * s * g⁻¹ := by
  have : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient H.obj I) := hI.torus.isCocomm k _
  have : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient H.obj (I.conjugate g)) :=
    (hI.conjugate g).torus.isCocomm k _
  -- `g T g⁻¹` and `T` are maximal tori of the centralizer of `g S g⁻¹`, conjugate by a point `c`.
  obtain ⟨c, hc, hcI⟩ := (hI.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq hI
    (B := pointCentralizer ((fun s ↦ g * s * g⁻¹) '' S))
    (pointCentralizer_le_of_isCocomm (Set.forall_mem_image.mpr fun s hs ↦
      (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff I g s).mpr (hS hs)))
    (pointCentralizer_le_of_isCocomm (Set.forall_mem_image.mpr hgS))
  refine ⟨c * g, ?_, fun s hs ↦ ?_⟩
  · rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, conjugate_mul, hcI]
  · have hcs := Subgroup.mem_centralizer_iff.mp
      ((quotientPointsSubgroup_pointCentralizer _).le hc) _ (Set.mem_image_of_mem _ hs)
    calc c * g * s * (c * g)⁻¹ = c * (g * s * g⁻¹) * c⁻¹ := by group
      _ = g * s * g⁻¹ := mul_inv_eq_iff_eq_mul.mpr hcs.symm

/-- **A nonzero power of a semisimple point is conjugate into a given maximal torus**, over an
algebraically closed field. The group may be disconnected, and then the point itself need not lie in
a torus. -/
theorem IsMaximalTorus.exists_mul_pow_mul_inv_mem (hI : IsMaximalTorus k H.obj I)
    {γ : WithConv (H →ₐ[k] k)} (hγ : HopfAlgebra.IsSemisimplePoint γ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ g : WithConv (H →ₐ[k] k),
      g * γ ^ n * g⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) := by
  -- The powers of a neat power of `γ` are dense in a torus, which lies in a maximal torus.
  obtain ⟨n, hn, hneat⟩ := HopfAlgebra.exists_isNeatPoint_pow γ
  obtain ⟨J, hJ, hJT⟩ := exists_isMaximalTorus_le _
    ((HopfAlgebra.torusCommHopfAlgProperty_quotient_vanishingIdeal_zpowers_iff_isNeatPoint
      (hγ.pow n)).mpr hneat)
  obtain ⟨g, rfl⟩ := hJT.exists_conjugate_eq hI
  exact ⟨n, hn, g, (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff J g _).mpr
    ((le_vanishingIdeal_iff _ J).mp hJ (Subgroup.mem_zpowers _))⟩

end TauCeti.HopfIdeal
