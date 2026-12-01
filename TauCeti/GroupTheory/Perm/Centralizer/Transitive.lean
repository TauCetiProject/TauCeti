/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.GroupTheory.Perm.Centralizer.Basic
import TauCeti.GroupTheory.GroupAction.Centralizer
import TauCeti.GroupTheory.GroupAction.Primitive
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# The structure of the centralizer of a transitive permutation group

Let `H` be a group of permutations of `Ω`, with centralizer `C` in `Equiv.Perm Ω`, and let `a` be a
point with stabilizer `H_a` in `H`. The orbit of `a` under `C` is the set of points whose
stabilizer in `H` is `H_a`, and `C` is transitive exactly when `H` acts freely.

Suppose that `H` is transitive. Then `C` acts freely and is isomorphic to the quotient
`N_H(H_a) / H_a` of the normalizer of the stabilizer, the class of `n` acting by
`h • a ↦ (h * n⁻¹) • a`. So `C` is trivial exactly when `H_a` is its own normalizer. When `H` is
regular, `C` is regular and isomorphic to `H`, and the centralizer of `C` is `H`. When `H` is
commutative, `C = H`. When `H` is primitive and does not act freely, `C` is trivial.

## Main definitions

* `Subgroup.normalizerQuotientStabilizerMulEquivCentralizer`: the isomorphism from
  `N_H(H_a) / H_a` onto the centralizer of a transitive group `H`.
* `Subgroup.regularMulEquivCentralizer`: the isomorphism from a regular group `H` onto its
  centralizer.

## Main results

* `Subgroup.normalizerQuotientStabilizerMulEquivCentralizer_mk_smul`: the class of `n` sends `h • a`
  to `(h * n⁻¹) • a`.
* `Subgroup.orbit_centralizer_eq_setOf_stabilizer_eq`: the orbit of `a` under the centralizer of
  any permutation group is the set of points with the same stabilizer as `a`.
* `Subgroup.orbit_centralizer_eq_fixedPoints_stabilizer`: for a transitive group and a finite
  stabilizer of `a`, that orbit is the set of fixed points of the stabilizer.
* `Subgroup.centralizer_eq_bot_iff_normalizer_stabilizer_eq_self`: the centralizer of a transitive
  group is trivial exactly when a point stabilizer is its own normalizer.
* `Subgroup.isPretransitive_centralizer_of_isCancelSMul`,
  `Subgroup.isPretransitive_centralizer_iff_isCancelSMul`: the centralizer of a group acting freely
  is transitive, and the centralizer is transitive exactly when the group acts freely.
* `Subgroup.centralizer_centralizer_eq_of_regular`: a regular group is the centralizer of its
  centralizer.
* `Subgroup.regularMulEquivCentralizer_apply_smul`: for a regular group `H`, the element `h` goes to
  the permutation `k • a ↦ (k * h⁻¹) • a`.
* `Subgroup.centralizer_eq_self_of_isPretransitive_of_isMulCommutative`: a transitive commutative
  group is its own centralizer.
* `Subgroup.centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul`: a primitive group that does
  not act freely has trivial centralizer.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §4.2, Lemma 4.2A and Theorem 4.2A, pp. 108-109.
* J. S. Milne, *Group Theory*, Chapter 1 (transitive `G`-sets, coset spaces, and
  `G`-automorphisms), for the automorphisms of a coset space as a normalizer quotient.
* M. H. Millington, *Subgroups of the classical modular group*, J. London Math. Soc. (2) 1 (1969),
  351-357, for the permutation representations on coset spaces used in the construction.
-/

public section

namespace Subgroup

open MulAction

variable {G Ω : Type*}

section OrbitTransport

variable [Group G] [MulAction G Ω] {a b : Ω}

variable (G) in
open Classical in
/-- For points `a` and `b` with the same stabilizer, the map sending `g • a` to `g • b`, a point
`g • b` outside the orbit of `a` to `g • a`, and fixing every other point. -/
private noncomputable def orbitTransport (a b x : Ω) : Ω :=
  if hx : x ∈ orbit G a then (mem_orbit_iff.mp hx).choose • b
  else if hx : x ∈ orbit G b then (mem_orbit_iff.mp hx).choose • a
  else x

private theorem orbitTransport_smul (hab : stabilizer G a = stabilizer G b) (g : G) :
    orbitTransport G a b (g • a) = g • b := by
  rw [orbitTransport, dite_eq_left (mem_orbit a g)]
  exact (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer b _ g).mpr
    (hab ▸ (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer a _ g).mp
      (mem_orbit_iff.mp (mem_orbit a g)).choose_spec)

private theorem orbitTransport_smul_of_notMem (hab : stabilizer G a = stabilizer G b) (g : G)
    (hg : g • b ∉ orbit G a) : orbitTransport G a b (g • b) = g • a := by
  rw [orbitTransport, dite_eq_right hg, dite_eq_left (mem_orbit b g)]
  exact (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer a _ g).mpr
    (hab ▸ (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer b _ g).mp
      (mem_orbit_iff.mp (mem_orbit b g)).choose_spec)

private theorem orbitTransport_of_notMem {x : Ω} (ha : x ∉ orbit G a) (hb : x ∉ orbit G b) :
    orbitTransport G a b x = x := by
  rw [orbitTransport, dite_eq_right ha, dite_eq_right hb]

private theorem orbitTransport_orbitTransport (hab : stabilizer G a = stabilizer G b) (x : Ω) :
    orbitTransport G b a (orbitTransport G a b x) = x := by
  by_cases hxa : x ∈ orbit G a
  · obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hxa
    rw [orbitTransport_smul hab, orbitTransport_smul hab.symm]
  by_cases hxb : x ∈ orbit G b
  · obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hxb
    -- If `g • a` lay in the orbit of `b`, the two orbits would coincide.
    rw [orbitTransport_smul_of_notMem hab g hxa]
    exact orbitTransport_smul_of_notMem hab.symm g fun hmem ↦
      hxa (((orbit_smul g a).symm.trans (orbit_eq_iff.mpr hmem)) ▸ mem_orbit b g)
  · rw [orbitTransport_of_notMem hxa hxb, orbitTransport_of_notMem hxb hxa]

private theorem orbitTransport_smul_apply (hab : stabilizer G a = stabilizer G b) (g : G) (x : Ω) :
    orbitTransport G a b (g • x) = g • orbitTransport G a b x := by
  have hg (c y : Ω) (hy : y ∉ orbit G c) : g • y ∉ orbit G c := fun hmem ↦
    hy (by simpa using mem_orbit_of_mem_orbit g⁻¹ hmem)
  by_cases hxa : x ∈ orbit G a
  · obtain ⟨h, rfl⟩ := mem_orbit_iff.mp hxa
    rw [← mul_smul, orbitTransport_smul hab, orbitTransport_smul hab, mul_smul]
  by_cases hxb : x ∈ orbit G b
  · obtain ⟨h, rfl⟩ := mem_orbit_iff.mp hxb
    rw [orbitTransport_smul_of_notMem hab h hxa, ← mul_smul,
      orbitTransport_smul_of_notMem hab _ (mul_smul g h b ▸ hg a _ hxa), mul_smul]
  · rw [orbitTransport_of_notMem hxa hxb, orbitTransport_of_notMem (hg a x hxa) (hg b x hxb)]

end OrbitTransport

variable (H : Subgroup (Equiv.Perm Ω))

/-- The orbit of a point under the centralizer of a permutation group consists of the points with
the same stabilizer. -/
theorem orbit_centralizer_eq_setOf_stabilizer_eq (a : Ω) :
    orbit (centralizer (H : Set (Equiv.Perm Ω))) a = {b | stabilizer H b = stabilizer H a} := by
  ext b
  rw [mem_orbit_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    exact stabilizer_centralizer_smul H c a
  -- The permutation `σ` with underlying map `orbitTransport H a b` commutes with `H` and sends `a`
  -- to `b`.
  let σ : Equiv.Perm Ω := ⟨orbitTransport H a b, orbitTransport H b a,
    orbitTransport_orbitTransport hab.symm, orbitTransport_orbitTransport hab⟩
  refine ⟨⟨σ, mem_centralizer_iff.mpr fun h hh ↦ Equiv.ext fun x ↦ ?_⟩, ?_⟩
  · lift h to H using hh
    have key := orbitTransport_smul_apply hab.symm h x
    rw [Subgroup.smul_def, Subgroup.smul_def, Equiv.Perm.smul_def, Equiv.Perm.smul_def] at key
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact key.symm
  · rw [Subgroup.mk_smul, Equiv.Perm.smul_def]
    simpa only [σ, Equiv.coe_fn_mk, one_smul] using orbitTransport_smul hab.symm (1 : H)

section Pretransitive

variable [IsPretransitive H Ω]

private theorem range_quotientStabilizerEquiv_permutationRepresentation (a : Ω) :
    Set.range ((TauCeti.quotientStabilizerEquiv H a).permutationRepresentation (G := H)) =
      (H : Set (Equiv.Perm Ω)) := by
  have h : (TauCeti.quotientStabilizerEquiv H a).permutationRepresentation = H.subtype :=
    (TauCeti.quotientStabilizerEquiv H a).permutationRepresentation_eq_of_map_smul
      (fun g q ↦ TauCeti.quotientStabilizerEquiv_smul H a g q)
  rw [h]
  exact Subtype.range_coe_subtype

/-- For a transitive permutation group `H`, right multiplication by the inverse of a normalizer
representative induces a centralizing permutation. This identifies the normalizer quotient of a
point stabilizer of `H` with the centralizer of `H`. -/
noncomputable def normalizerQuotientStabilizerMulEquivCentralizer (a : Ω) :
    (stabilizer H a).normalizerQuotient ≃* centralizer (H : Set (Equiv.Perm Ω)) :=
  let e := TauCeti.quotientStabilizerEquiv H a
  (MulEquiv.inv' _).trans <|
    e.centralizerPermutationRepresentationQuotientMulEquiv.symm.trans
      (MulEquiv.subgroupCongr (congrArg centralizer
        (range_quotientStabilizerEquiv_permutationRepresentation H a)))

/-- The centralizer of the coset representation, read on `Ω` through
`TauCeti.quotientStabilizerEquiv`: the permutation attached to the class of a normalizer element
`n` sends the translate `h • a` to `(h * n) • a`. -/
private theorem coe_centralizerPermutationRepresentationQuotientMulEquiv_symm_smul (a : Ω)
    (n : normalizer (stabilizer H a : Set H)) (h : H) :
    ((TauCeti.quotientStabilizerEquiv H a).centralizerPermutationRepresentationQuotientMulEquiv.symm
      (MulOpposite.op (n : (stabilizer H a).normalizerQuotient)) : Equiv.Perm Ω) (h • a) =
        (h * (n : H)) • a := by
  simp only [← TauCeti.quotientStabilizerEquiv_mk H a,
    Equiv.coe_centralizerPermutationRepresentationQuotientMulEquiv_symm_apply]

/-- The class of a normalizer element `n` acts as the permutation that the centralizer of the
coset representation attaches to the class of `n⁻¹`. -/
private theorem normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_eq (a : Ω)
    (n : normalizer (stabilizer H a : Set H)) (x : Ω) :
    normalizerQuotientStabilizerMulEquivCentralizer H a (n : (stabilizer H a).normalizerQuotient) •
      x = ((TauCeti.quotientStabilizerEquiv H a
        ).centralizerPermutationRepresentationQuotientMulEquiv.symm (MulOpposite.op
          ((n⁻¹ : normalizer (stabilizer H a : Set H)) : (stabilizer H a).normalizerQuotient)) :
        Equiv.Perm Ω) x :=
  -- This exposes the definition of `normalizerQuotientStabilizerMulEquivCentralizer` as a
  -- composite: inversion, then the inverse of the coset-representation equivalence, then a
  -- `MulEquiv.subgroupCongr`, which does not change the underlying permutation. The centralizer
  -- acts on `Ω` by applying that permutation.
  rfl

/-- The class of a normalizer element `n` acts on the translate `h • a` by right multiplication
of `h` by `n⁻¹`. -/
@[simp]
theorem normalizerQuotientStabilizerMulEquivCentralizer_mk_smul (a : Ω)
    (n : normalizer (stabilizer H a : Set H)) (h : H) :
    normalizerQuotientStabilizerMulEquivCentralizer H a
      (n : (stabilizer H a).normalizerQuotient) • (h • a) = (h * (n : H)⁻¹) • a := by
  rw [normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_eq,
    coe_centralizerPermutationRepresentationQuotientMulEquiv_symm_smul, coe_inv]

/-- For a transitive permutation group with a finite point stabilizer, the orbit under the
centralizer is the fixed-point set of that stabilizer. In particular this holds for a transitive
group on a finite set of points. -/
theorem orbit_centralizer_eq_fixedPoints_stabilizer (a : Ω) [Finite (stabilizer H a)] :
    orbit (centralizer (H : Set (Equiv.Perm Ω))) a = fixedPoints (stabilizer H a) Ω := by
  rw [orbit_centralizer_eq_setOf_stabilizer_eq]
  ext b
  rw [Set.mem_ofPred_eq, mem_fixedPoints]
  constructor
  · intro h g
    rw [Subgroup.smul_def]
    exact mem_stabilizer_iff.mp (h.ge g.property)
  · intro h
    obtain ⟨g, hg⟩ := exists_smul_eq H a b
    let e := stabilizerEquivStabilizer hg.symm
    have : Finite (stabilizer H b) := Finite.of_injective _ e.symm.injective
    exact (eq_of_le_of_card_ge (fun s hs ↦ mem_stabilizer_iff.mpr (h ⟨s, hs⟩))
      (Nat.card_congr e.toEquiv).ge).symm

/-- The centralizer of a transitive permutation group is trivial exactly when a point stabilizer is
self-normalizing. -/
theorem centralizer_eq_bot_iff_normalizer_stabilizer_eq_self (a : Ω) :
    centralizer (H : Set (Equiv.Perm Ω)) = ⊥ ↔
      normalizer (stabilizer H a : Set H) = stabilizer H a := by
  rw [normalizer_stabilizer_eq_self_iff]
  constructor
  · intro hc h hh
    have hmem : h • a ∈ orbit (centralizer (H : Set (Equiv.Perm Ω))) a := by
      rwa [orbit_centralizer_eq_setOf_stabilizer_eq]
    obtain ⟨c, hca⟩ := mem_orbit_iff.mp hmem
    have hc1 : (c : Equiv.Perm Ω) = 1 := Subgroup.mem_bot.mp (hc ▸ c.property)
    simpa [Subgroup.smul_def, hc1] using hca.symm
  · intro hn
    refine (eq_bot_iff_forall _).mpr fun c hc ↦ eq_one_of_mem_centralizer_of_apply_eq
      inferInstance hc (i := a) ?_
    obtain ⟨h, hh⟩ := exists_smul_eq H a (c a)
    rw [← hh]
    exact hn _ (hh ▸ stabilizer_centralizer_smul H ⟨c, hc⟩ a)

end Pretransitive

/-- The centralizer of a permutation group acting freely is transitive. -/
theorem isPretransitive_centralizer_of_isCancelSMul [IsCancelSMul H Ω] :
    IsPretransitive (centralizer (H : Set (Equiv.Perm Ω))) Ω :=
  ⟨fun a b ↦ mem_orbit_iff.mp <| by
    rw [orbit_centralizer_eq_setOf_stabilizer_eq, Set.mem_ofPred_eq,
      IsCancelSMul.stabilizer_eq_bot, IsCancelSMul.stabilizer_eq_bot]⟩

/-- Transitivity of the centralizer is equivalent to freeness of the original action. -/
@[simp]
theorem isPretransitive_centralizer_iff_isCancelSMul :
    IsPretransitive (centralizer (H : Set (Equiv.Perm Ω))) Ω ↔ IsCancelSMul H Ω := by
  refine ⟨fun h ↦ isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g a ha ↦ ?_,
    fun _ ↦ isPretransitive_centralizer_of_isCancelSMul H⟩
  refine eq_of_smul_eq_smul fun (b : Ω) ↦ ?_
  obtain ⟨c, rfl⟩ := h.exists_smul_eq a b
  rw [one_smul, ← centralizer_smul_comm, ha]

/-- The centralizer of the centralizer of a regular permutation group is the original group. -/
theorem centralizer_centralizer_eq_of_regular [IsPretransitive H Ω] [IsCancelSMul H Ω] :
    centralizer (centralizer (H : Set (Equiv.Perm Ω)) : Set (Equiv.Perm Ω)) = H := by
  have := isPretransitive_centralizer_of_isCancelSMul H
  have := isCancelSMul_centralizer_of_faithfulSMul_of_isPretransitive (Ω := Ω)
    (centralizer (H : Set (Equiv.Perm Ω)))
  exact (TauCeti.eq_of_le_of_isPretransitive_of_isCancelSMul_of_faithfulSMul
    (X := Ω) (le_centralizer_iff.mp (le_refl (centralizer (H : Set (Equiv.Perm Ω)))))).symm

/-- A transitive commutative permutation group is its own centralizer. -/
theorem centralizer_eq_self_of_isPretransitive_of_isMulCommutative [IsPretransitive H Ω]
    [IsMulCommutative H] : centralizer (H : Set (Equiv.Perm Ω)) = H := by
  have := isCancelSMul_centralizer_of_faithfulSMul_of_isPretransitive (Ω := Ω) H
  exact (TauCeti.eq_of_le_of_isPretransitive_of_isCancelSMul_of_faithfulSMul
    (X := Ω) (le_centralizer_iff_isMulCommutative.mpr inferInstance)).symm

/-- For a regular permutation group, the centralizer is isomorphic to the group itself. -/
noncomputable def regularMulEquivCentralizer [IsPretransitive H Ω] [IsCancelSMul H Ω] (a : Ω) :
    H ≃* centralizer (H : Set (Equiv.Perm Ω)) :=
  QuotientGroup.quotientBot.symm.trans <|
    (normalizerQuotientEquivQuotientOfNormal (H := (⊥ : Subgroup H))).symm.trans <|
      (normalizerQuotientCongr (IsCancelSMul.stabilizer_eq_bot (G := H) a)).symm.trans <|
        normalizerQuotientStabilizerMulEquivCentralizer H a

/-- The isomorphism of a regular group with its centralizer sends an element `n`, taken in the
normalizer of the stabilizer of `a`, to the image of the class of `n` under
`normalizerQuotientStabilizerMulEquivCentralizer`. -/
private theorem regularMulEquivCentralizer_coe [IsPretransitive H Ω] [IsCancelSMul H Ω] (a : Ω)
    (n : normalizer (stabilizer H a : Set H)) :
    regularMulEquivCentralizer H a n = normalizerQuotientStabilizerMulEquivCentralizer H a
      (n : (stabilizer H a).normalizerQuotient) :=
  -- This exposes the definition of `regularMulEquivCentralizer` as a composite: each of
  -- `QuotientGroup.quotientBot`, `normalizerQuotientEquivQuotientOfNormal` and
  -- `normalizerQuotientCongr` sends the class of an element to the class of the same element.
  rfl

/-- The centralizer isomorphism acts in regular coordinates by right multiplication by
the inverse. -/
@[simp]
theorem regularMulEquivCentralizer_apply_smul [IsPretransitive H Ω] [IsCancelSMul H Ω]
    (a : Ω) (h k : H) :
    regularMulEquivCentralizer H a h • (k • a) = (k * h⁻¹) • a := by
  have hh : h ∈ normalizer (stabilizer H a : Set H) := by
    rw [IsCancelSMul.stabilizer_eq_bot, normalizer_eq_top]
    exact mem_top h
  lift h to normalizer (stabilizer H a : Set H) using hh
  rw [regularMulEquivCentralizer_coe, normalizerQuotientStabilizerMulEquivCentralizer_mk_smul]

/-- A primitive permutation group with a nontrivial stabilizer has trivial centralizer. -/
theorem centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul [IsPreprimitive H Ω]
    (hreg : ¬ IsCancelSMul H Ω) : centralizer (H : Set (Equiv.Perm Ω)) = ⊥ := by
  rw [isCancelSMul_iff_stabilizer_eq_bot, not_forall] at hreg
  obtain ⟨a, ha⟩ := hreg
  refine (eq_bot_iff_forall _).mpr fun c hc ↦ eq_one_of_mem_centralizer_of_apply_eq
    inferInstance hc (i := a) ?_
  have hfix : (⟨c, hc⟩ : centralizer (H : Set (Equiv.Perm Ω))) • a ∈
      fixedPoints (stabilizer H a) Ω := mem_fixedPoints.mpr fun g ↦ by
    rw [Subgroup.smul_def g]
    exact mem_stabilizer_iff.mp ((stabilizer_centralizer_smul H ⟨c, hc⟩ a).ge g.property)
  rwa [TauCeti.MulAction.fixedPoints_stabilizer_eq_singleton a ha, Set.mem_singleton_iff,
    Subgroup.mk_smul, Equiv.Perm.smul_def] at hfix

end Subgroup
