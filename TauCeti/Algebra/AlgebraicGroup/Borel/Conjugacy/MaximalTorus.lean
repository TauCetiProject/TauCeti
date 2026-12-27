/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
public import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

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

That the `T`-fixed cosets correspond bijectively to the Borel subgroups containing `T` needs
`N_G(B) = B` (Milne, Theorem 17.48) and is not proved here. For reductive groups, the equality
`N_G(B) = B` on rational points is
`TauCeti.reductiveCommHopfAlgProperty.mem_quotientPointsSubgroup_of_conjugate_eq_self`.

Coordinate rings reverse arrows: a closed subgroup is cut out by a Hopf ideal, a larger subgroup
has a smaller ideal, and `I.conjugate g` cuts out `g T g⁻¹` when `I` cuts out `T`.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus.exists_conjugate_eq`: any two maximal tori are conjugate.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_quotientPointsSubgroup_conjugate_eq`: two maximal
  tori of `G` inside a closed subgroup are conjugate by one of its rational points.
* `TauCeti.HopfIdeal.IsMaximalTorus.isMaximalTorus_iff_exists_eq_conjugate`: the maximal tori are
  exactly the conjugates of any one of them.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_conjugate_eq`: the normalizer of a
  maximal torus permutes transitively the Borel subgroups containing it.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_conjugate_eq_of_isBorelCandidate`: two
  smooth connected solvable subgroups containing `T` can be enlarged, inside a closed subgroup
  containing both, to subgroups conjugate by a point of that subgroup normalizing `T`.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_smul_mk_eq`: the normalizer of a
  maximal torus `T` permutes transitively the cosets of a closed subgroup fixed by `T`.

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
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k H B).mp hB).1
  obtain ⟨g, rfl⟩ := hB.exists_conjugate_eq hC
  -- `g T g⁻¹` and `T` are maximal tori of `g B g⁻¹`, conjugate by one of its points `c`.
  obtain ⟨c, hc, hcI⟩ := (hI.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq hI
    (conjugate_mono g hBI) hCI
  refine ⟨c * g, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, conjugate_mul, hcI]
  · rw [conjugate_mul, conjugate_eq_self_of_mem_quotientPointsSubgroup _ hc]

/-- **Smooth connected solvable subgroups around a maximal torus are conjugate up to enlargement.**
Over an algebraically closed field, let the closed subgroup `Q` contain two smooth connected
solvable subgroups `C₁` and `C₂`, both containing the maximal torus `T`. They can be enlarged inside
`Q` to such subgroups `B₁` and `B₂` which are conjugate by a rational point of `Q` normalizing `T`.
In Hopf ideal order, `Q ≤ B₁ ≤ C₁` says that `B₁` lies between `C₁` and `Q`. -/
theorem IsMaximalTorus.exists_mem_stabilizer_conjugate_eq_of_isBorelCandidate
    {Q C₁ C₂ : HopfIdeal k H} (hI : IsMaximalTorus k H.obj I) (h₁ : IsBorelCandidate k H C₁)
    (h₂ : IsBorelCandidate k H C₂) (hQ₁ : Q ≤ C₁) (hQ₂ : Q ≤ C₂) (h₁I : C₁ ≤ I) (h₂I : C₂ ≤ I) :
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
  obtain ⟨n, hn, hnB⟩ := (hI.map_of_le (hQ₁.trans h₁I)).exists_mem_stabilizer_conjugate_eq
    hB₁ hB₂ hB₁I hB₂I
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

end TauCeti.HopfIdeal
