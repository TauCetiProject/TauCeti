/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Chamber
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
public import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.RootSpan
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
import TauCeti.LinearAlgebra.RootSystem.Weyl.Comparison
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.ConvexHull

/-!
# The dominant representative of a Weyl orbit

Let `P` be a finite reduced crystallographic root pairing over a linearly ordered domain and `b` a
base. The closed dominant chamber of `b` is a strict fundamental domain for the Weyl group
(`TauCeti.existsUnique_mem_orbit_inter_dominantChamber`), so every weight `x` has exactly one
dominant weight in its Weyl orbit. This file names it `RootPairing.dominantRepresentative P b x`
and proves its calculus: it depends only on the Weyl orbit of `x`, it is idempotent, it is
equivariant for automorphisms of the root pairing once the base is transported, it carries
negation to the opposition automorphism `-w₀`, and it lies above `x` in integral root dominance
when `x` is integral.

Applied to the flipped pairing `P.flip` this gives the dominant representative of a Weyl orbit of
coweights, for instance of the geometric conjugacy class of a cocharacter of a reductive group.

## Main definitions

* `RootPairing.dominantRepresentative P b x`: the dominant weight in the Weyl orbit of `x`.
* `RootPairing.weylOrbitEquivDominantChamber P b`: the bijection from Weyl orbits of weights to
  dominant weights.

## Main results

* `RootPairing.eq_dominantRepresentative_iff`: the characterization by orbit and dominance.
* `RootPairing.dominantRepresentative_eq_iff`: two weights have the same dominant representative
  exactly when they lie in one Weyl orbit.
* `RootPairing.Equiv.weightEquiv_dominantRepresentative`: transport along an equivalence of root
  pairings.
* `RootPairing.dominantRepresentative_map_smul`: equivariance under automorphisms, and
  `RootPairing.dominantRepresentative_smul_of_mem_basedAut` for those preserving the base.
* `RootPairing.Hom.weightMap_dominantRepresentative` and
  `RootPairing.Hom.coweightMap_dominantRepresentative`: a morphism of root pairings compatible with
  the bases commutes with taking the dominant representative of a weight and of a coweight.
* `RootPairing.mk_rootSpan_dominantRepresentative`: a weight and its dominant representative agree
  modulo the span of the roots.
* `RootPairing.dominantRepresentative_neg`: the representative of `-x` is `-w₀` applied to that of
  `x`.
* `RootPairing.dominantRepresentative_dominantRepresentative_of_range_reflection_subset`: passing
  first to the dominant representative for a root pairing with fewer reflections, such as that of a
  Levi subgroup, does not change the dominant representative.
* `RootPairing.rootLE_dominantRepresentative`: an integral weight lies below its dominant
  representative. `RootPairing.rootConeLE_dominantRepresentative` is the version for cone dominance,
  for every weight.
* `RootPairing.isGreatest_toLinearMap_image_orbit`: for a dominant weight `x`, the value
  `⟨x, y'⟩` at the dominant representative `y'` of a coweight `y` is the largest value of `y` on the
  Weyl orbit of `x`.
* `RootPairing.dominantRepresentative_baseChange_tmul`: for a root datum over `ℤ`, taking the
  dominant representative commutes with extension of scalars to `ℚ`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter V, §3.3, Theorem 2, and
  Chapter VI, §1.10.
-/

public section

open MulAction TauCeti TensorProduct

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] [IsDomain R] [IsOrderedAddMonoid R]
  (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **The dominant representative** of the Weyl orbit of a weight `x`: the only weight in the orbit
of `x` lying in the closed dominant chamber of the base `b`. -/
noncomputable def dominantRepresentative (x : M) : M :=
  (existsUnique_mem_orbit_inter_dominantChamber P b x).choose

/-- The dominant representative lies in the Weyl orbit. -/
theorem dominantRepresentative_mem_orbit (x : M) :
    P.dominantRepresentative b x ∈ orbit P.weylGroup x :=
  (existsUnique_mem_orbit_inter_dominantChamber P b x).choose_spec.1.1

/-- The dominant representative is dominant. -/
theorem dominantRepresentative_mem_dominantChamber (x : M) :
    P.dominantRepresentative b x ∈ dominantChamber P b :=
  (existsUnique_mem_orbit_inter_dominantChamber P b x).choose_spec.1.2

variable {P b}

/-- A weight and its dominant representative agree modulo the span of the roots. -/
@[simp]
theorem mk_rootSpan_dominantRepresentative (x : M) :
    (Submodule.Quotient.mk (P.dominantRepresentative b x) : M ⧸ P.rootSpan R) =
      Submodule.Quotient.mk x := by
  obtain ⟨w, hw⟩ := mem_orbit_iff.mp (P.dominantRepresentative_mem_orbit b x)
  rw [← hw]
  exact weylGroup.mk_rootSpan_smul w x

/-- **Characterization of the dominant representative**: it is the dominant weight in the Weyl
orbit. -/
theorem eq_dominantRepresentative_iff {x y : M} :
    y = P.dominantRepresentative b x ↔ y ∈ orbit P.weylGroup x ∧ y ∈ dominantChamber P b := by
  refine ⟨?_, fun h ↦ (existsUnique_mem_orbit_inter_dominantChamber P b x).unique h
    ⟨P.dominantRepresentative_mem_orbit b x, P.dominantRepresentative_mem_dominantChamber b x⟩⟩
  rintro rfl
  exact ⟨P.dominantRepresentative_mem_orbit b x, P.dominantRepresentative_mem_dominantChamber b x⟩

/-- **Two weights have the same dominant representative exactly when they lie in one Weyl
orbit.** -/
theorem dominantRepresentative_eq_iff {x y : M} :
    P.dominantRepresentative b x = P.dominantRepresentative b y ↔ x ∈ orbit P.weylGroup y := by
  rw [eq_dominantRepresentative_iff,
    and_iff_left (P.dominantRepresentative_mem_dominantChamber b x),
    ← orbit_eq_iff, ← orbit_eq_iff,
    orbit_eq_iff.mpr (P.dominantRepresentative_mem_orbit b x)]

/-- A weight is its own dominant representative exactly when it is dominant. -/
@[simp]
theorem dominantRepresentative_eq_self_iff {x : M} :
    P.dominantRepresentative b x = x ↔ x ∈ dominantChamber P b := by
  rw [eq_comm, eq_dominantRepresentative_iff, and_iff_right (mem_orbit_self x)]

variable (P b)

/-- Taking the dominant representative is idempotent. -/
@[simp]
theorem dominantRepresentative_dominantRepresentative (x : M) :
    P.dominantRepresentative b (P.dominantRepresentative b x) = P.dominantRepresentative b x :=
  dominantRepresentative_eq_self_iff.mpr (P.dominantRepresentative_mem_dominantChamber b x)

/-- The dominant representative depends only on the Weyl orbit. -/
@[simp]
theorem dominantRepresentative_weylGroup_smul (w : P.weylGroup) (x : M) :
    P.dominantRepresentative b (w • x) = P.dominantRepresentative b x :=
  dominantRepresentative_eq_iff.mpr (mem_orbit x w)

/-- **Passing through a root pairing with fewer reflections** on the same spaces, such as the root
pairing of a Levi subgroup: the dominant representative of a weight for `P` is that of its dominant
representative for `Q`. -/
theorem dominantRepresentative_dominantRepresentative_of_range_reflection_subset {κ : Type*}
    [Finite κ] {Q : RootPairing κ R M N} [Q.IsCrystallographic] [Q.IsReduced]
    (h : Set.range Q.reflection ⊆ Set.range P.reflection) (c : Q.Base) (x : M) :
    P.dominantRepresentative b (Q.dominantRepresentative c x) = P.dominantRepresentative b x :=
  dominantRepresentative_eq_iff.mpr <|
    orbit_weylGroup_subset_of_range_reflection_subset h x (Q.dominantRepresentative_mem_orbit c x)

/-- The dominant representative of `0` is `0`. -/
@[simp]
theorem dominantRepresentative_zero : P.dominantRepresentative b 0 = 0 :=
  dominantRepresentative_eq_self_iff.mpr (zero_mem_dominantChamber P b)

variable {P b} in
/-- **Morphisms commute with taking the dominant representative**, if every simple root of the base
`c` of the target is the image of a simple root of `b`. The weight map need be neither injective nor
surjective. -/
theorem Hom.weightMap_dominantRepresentative {ι₂ M₂ N₂ : Type*} [Finite ι₂] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂}
    [Q.IsCrystallographic] [Q.IsReduced] (f : P.Hom Q) {c : Q.Base}
    (hbase : ∀ i ∈ c.support, f.indexEquiv.symm i ∈ b.support) (x : M) :
    f.weightMap (P.dominantRepresentative b x) = Q.dominantRepresentative c (f.weightMap x) := by
  refine eq_dominantRepresentative_iff.mpr ⟨?_, (mem_dominantChamber _ _ _).mpr fun i hi ↦ ?_⟩
  · obtain ⟨w, hw⟩ := mem_orbit_iff.mp (P.dominantRepresentative_mem_orbit b x)
    obtain ⟨v, hv⟩ := f.exists_weylGroup_smul_weightMap w
    exact ⟨v, (hv x).trans (congrArg _ hw)⟩
  · rw [← f.indexEquiv.apply_symm_apply i, f.coroot'_weightMap]
    exact (mem_dominantChamber _ _ _).mp (P.dominantRepresentative_mem_dominantChamber b x) _
      (hbase i hi)

omit [P.IsReduced] in
variable {P b} in
/-- **Morphisms commute with taking the dominant representative of a coweight**, if they carry
simple roots to simple roots. This is `RootPairing.Hom.weightMap_dominantRepresentative` for the
flipped morphism. The coweight map need be neither injective nor surjective. -/
theorem Hom.coweightMap_dominantRepresentative {ι₂ M₂ N₂ : Type*} [Finite ι₂] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂}
    [Q.IsCrystallographic] [P.flip.IsReduced] [Q.flip.IsReduced] (f : P.Hom Q) {c : Q.Base}
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) (y : N₂) :
    f.coweightMap (Q.flip.dominantRepresentative c.flip y) =
      P.flip.dominantRepresentative b.flip (f.coweightMap y) := by
  rw [← f.flip_weightMap]
  refine f.flip.weightMap_dominantRepresentative (fun i hi ↦ ?_) y
  rw [Base.flip_support] at hi ⊢
  rw [f.flip_indexEquiv, _root_.Equiv.symm_symm]
  exact hbase i hi

variable {P} in
/-- **Transport of structure**: an equivalence `e` of root pairings carries the representative
dominant for `b` to the representative dominant for the transported base `b.map e`. -/
theorem Equiv.weightEquiv_dominantRepresentative {ι₂ M₂ N₂ : Type*} [Finite ι₂] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂}
    [Q.IsCrystallographic] [Q.IsReduced] (e : P.Equiv Q) (b : P.Base) (x : M) :
    e.weightEquiv (P.dominantRepresentative b x) =
      Q.dominantRepresentative (b.map e) (e.weightEquiv x) := by
  classical
  refine e.toHom.weightMap_dominantRepresentative (fun i hi ↦ ?_) x
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (b.support_map_eq e ▸ hi)
  rwa [_root_.Equiv.symm_apply_apply]

/-- An automorphism `g` of the root pairing carries the representative dominant for `b` to the
representative dominant for `b.map g`. This is
`RootPairing.Equiv.weightEquiv_dominantRepresentative` for the action of the automorphism group. -/
theorem dominantRepresentative_map_smul (g : P.Aut) (x : M) :
    P.dominantRepresentative (b.map g) (g • x) = g • P.dominantRepresentative b x := by
  rw [← Equiv.weightHom_apply_eq_smul, ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply,
    Equiv.weightEquiv_dominantRepresentative]

/-- **Equivariance**: an automorphism preserving the base commutes with taking the dominant
representative. -/
theorem dominantRepresentative_smul_of_mem_basedAut {g : P.Aut} (hg : g ∈ b.basedAut) (x : M) :
    P.dominantRepresentative b (g • x) = g • P.dominantRepresentative b x := by
  conv_lhs => rw [← Base.map_eq_of_mem_basedAut hg]
  exact P.dominantRepresentative_map_smul b g x

/-- **Weyl orbits of weights correspond to dominant weights.** -/
noncomputable def weylOrbitEquivDominantChamber :
    orbitRel.Quotient P.weylGroup M ≃ dominantChamber P b where
  toFun := Quotient.lift
    (fun x ↦ ⟨P.dominantRepresentative b x, P.dominantRepresentative_mem_dominantChamber b x⟩)
    fun _ _ h ↦ Subtype.ext (dominantRepresentative_eq_iff.mpr (orbitRel_apply.mp h))
  invFun x := Quotient.mk _ x.val
  left_inv := Quotient.ind fun x ↦
    Quotient.sound (orbitRel_apply.mpr (P.dominantRepresentative_mem_orbit b x))
  right_inv x := Subtype.ext (dominantRepresentative_eq_self_iff.mpr x.property)

/-- The bijection sends the orbit of `x` to its dominant representative. -/
@[simp]
theorem coe_weylOrbitEquivDominantChamber_mk (x : M) :
    (P.weylOrbitEquivDominantChamber b (Quotient.mk _ x) : M) = P.dominantRepresentative b x :=
  (rfl)

/-- The inverse bijection sends a dominant weight to its orbit. -/
@[simp]
theorem weylOrbitEquivDominantChamber_symm_apply (x : dominantChamber P b) :
    (P.weylOrbitEquivDominantChamber b).symm x = Quotient.mk _ x.val :=
  (rfl)

/-- Taking the dominant representative commutes with nonnegative scaling. -/
theorem dominantRepresentative_smul_of_nonneg [PosMulMono R] {t : R} (ht : 0 ≤ t) (x : M) :
    P.dominantRepresentative b (t • x) = t • P.dominantRepresentative b x := by
  obtain ⟨w, hw⟩ := mem_orbit_iff.mp (P.dominantRepresentative_mem_orbit b x)
  refine (eq_dominantRepresentative_iff.mpr ⟨⟨w, ?_⟩, smul_mem_dominantChamber P b ht
    (P.dominantRepresentative_mem_dominantChamber b x)⟩).symm
  exact (smul_comm w t x).trans congr(t • $hw)

/-- **The dominant representative of `-x`** is the opposition automorphism `-w₀` applied to the
dominant representative of `x`. -/
theorem dominantRepresentative_neg [CharZero R] (x : M) :
    P.dominantRepresentative b (-x) = oppositionAut P b • P.dominantRepresentative b x := by
  rw [← dominantRepresentative_smul_of_mem_basedAut P b (oppositionAut_mem_basedAut P b),
    oppositionAut_smul, ← smul_neg, dominantRepresentative_weylGroup_smul]

/-! ### Integral weights -/

section Integral

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **An integral weight lies below its dominant representative** in integral root dominance: the
difference is a natural combination of simple roots. -/
theorem rootLE_dominantRepresentative {x : M} (hint : x ∈ P.flip.coweightLattice) :
    P.rootLE b x (P.dominantRepresentative b x) := by
  obtain ⟨w, hw : w • x = P.dominantRepresentative b x⟩ := P.dominantRepresentative_mem_orbit b x
  have hwx : w • x ∈ P.flip.coweightLattice := by
    rw [Subgroup.smul_def]
    exact Equiv.smul_mem_coweightLattice_flip _ hint
  have hdom := P.dominantRepresentative_mem_dominantChamber b x
  rw [← hw] at hdom ⊢
  simpa only [inv_smul_smul] using
    rootLE_weylGroup_smul_of_mem_dominantChamber_of_mem_coweightLattice b hdom hwx w⁻¹

/-- An integral weight differs from its dominant representative by an element of the root
lattice. -/
theorem dominantRepresentative_sub_self_mem_rootSpan {x : M} (hint : x ∈ P.flip.coweightLattice) :
    P.dominantRepresentative b x - x ∈ P.rootSpan ℤ :=
  P.sub_mem_rootSpan_of_rootLE b (rootLE_dominantRepresentative b hint)

end Integral

/-- **Every weight lies below its dominant representative** in cone dominance. The integral form
is `RootPairing.rootLE_dominantRepresentative`. -/
theorem rootConeLE_dominantRepresentative {ι R M N : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (x : M) :
    P.rootConeLE b x (P.dominantRepresentative b x) := by
  obtain ⟨w, hw⟩ := mem_orbit_iff.mp (mem_orbit_symm.mp (P.dominantRepresentative_mem_orbit b x))
  simpa only [hw] using P.rootConeLE_weylGroup_smul_of_mem_dominantChamber b
    (P.dominantRepresentative_mem_dominantChamber b x) w

section Pairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N)
  [P.IsCrystallographic] [P.flip.IsReduced] (b : P.Base)

/-- **The pairing with a dominant representative is a maximum over the Weyl orbit**: for a dominant
weight `x` and any coweight `y` with dominant representative `y'`, the largest value of `⟨-, y⟩` on
the Weyl orbit of `x` is `⟨x, y'⟩`. -/
theorem isGreatest_toLinearMap_image_orbit {x : M} (hx : x ∈ dominantChamber P b) (y : N) :
    IsGreatest ((P.toLinearMap · y) '' orbit P.weylGroup x)
      (P.toLinearMap x (P.flip.dominantRepresentative b.flip y)) := by
  have := b.isReduced
  obtain ⟨u, hu⟩ := P.flip.dominantRepresentative_mem_orbit b.flip y
  obtain ⟨w, rfl⟩ := (weylGroupFlipEquiv P).surjective u
  -- `y' = w y`, and the pairing is invariant.
  have key (z : M) : P.toLinearMap (w • z) (P.flip.dominantRepresentative b.flip y) =
      P.toLinearMap z y :=
    hu ▸ P.toLinearMap_smul_weylGroupFlipEquiv_smul w z y
  refine ⟨⟨w⁻¹ • x, mem_orbit _ _, (key _).symm.trans (by rw [smul_inv_smul])⟩, ?_⟩
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine (key _).ge.trans ?_
  rw [← mul_smul]
  exact P.toLinearMap_le_of_mem_orbit_weylGroup b hx
    (P.flip.dominantRepresentative_mem_dominantChamber b.flip y) (P.flip.rootConeLE_refl b.flip _)
    (mem_orbit x _)

end Pairing

section BaseChange

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  [P.IsReduced] (b : P.Base) [Module.Free ℤ N] [Module.Finite ℤ N]

/-- **The dominant representative under extension of scalars to `ℚ`**: for `a ≥ 0`, the dominant
representative of `a ⊗ x` is `a ⊗ y`, where `y` is the dominant representative of `x`. -/
theorem dominantRepresentative_baseChange_tmul {a : ℚ} (ha : 0 ≤ a) (x : M) :
    (P.baseChange ℚ).dominantRepresentative (b.baseChange ℚ) (a ⊗ₜ x) =
      a ⊗ₜ P.dominantRepresentative b x := by
  obtain rfl | ha := ha.eq_or_lt
  · simp
  obtain ⟨w, hw⟩ := mem_orbit_iff.mp (P.dominantRepresentative_mem_orbit b x)
  -- A product of reflections of `P` acts on `a ⊗ x` as the same product for `P.baseChange ℚ`.
  obtain ⟨v, hv⟩ := exists_weylGroup_forall_rel_smul (Q := P.baseChange ℚ)
    (r := fun x y ↦ a ⊗ₜ x = y) (fun i ↦ ⟨i, by rintro x _ rfl; simp⟩) w
  exact (eq_dominantRepresentative_iff.mpr ⟨⟨v, (hv x _ rfl).symm.trans (by rw [hw])⟩,
    (tmul_mem_dominantChamber_baseChange_iff P b ha _).mpr
      (P.dominantRepresentative_mem_dominantChamber b x)⟩).symm

end BaseChange

section CorootSpan

variable {ι R S M N : Type*} [CommRing R] [CommRing S] [LinearOrder S] [Algebra R S]
  [FaithfulSMul R S] [IsDomain S] [IsOrderedAddMonoid S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M] [Finite ι]
  {P : RootPairing ι R M N} [(P.flip.baseChange S).IsCrystallographic]
  [(P.flip.baseChange S).IsReduced] {b : (P.flip.baseChange S).Base}

/-- A coweight over `S` and its dominant representative have the same image in `S ⊗ (N ⧸ RΦ^∨)`. -/
@[simp]
theorem baseChange_mkQ_corootSpan_dominantRepresentative (x : S ⊗[R] N) :
    (P.corootSpan R).mkQ.baseChange S ((P.flip.baseChange S).dominantRepresentative b x) =
      (P.corootSpan R).mkQ.baseChange S x := by
  rw [← rootSpan_flip, baseChange_mkQ_rootSpan_eq_iff, mk_rootSpan_dominantRepresentative]

end CorootSpan

end RootPairing
