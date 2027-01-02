/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Group.Action.Opposite
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.GroupTheory.GroupAction.BisetProduct
public import TauCeti.GroupTheory.GroupAction.Quotient.Equiv
public import TauCeti.GroupTheory.Subgroup.PartialGraph
public import TauCeti.GroupTheory.Subgroup.RightMulAction
public import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Action.TransferInstance
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Orbit.Sigma
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Transitive right-free bisets

We use a left action of `G × H` for a biset, with `(g, h) • x = g x h⁻¹`.
The two commuting actions are recovered by restriction to the factors, with
inversion on the right. In particular freeness on the right is cancellation for
the second factor, and inversion does not change its orbits.

* `TauCeti.exists_equiv_quotient_partialGraph_iff` classifies nonempty transitive
  right-free bisets as coset spaces of graphs of homomorphisms `φ : K →* H`, `K ≤ G`.
* `TauCeti.exists_equiv_sigma_quotient_partialGraph` decomposes any right-free biset
  as a disjoint union of these coset spaces, one for each orbit.
* `MonoidHom.exists_equiv_quotient_partialGraph_iff` describes when two such
  presentations agree by simultaneous conjugation in source and target.
* `MonoidHom.bisetProductEquivQuotientPartialGraph` identifies the balanced product
  `G ×_K H` with the graph coset space by inverting the second coordinate.
* `MonoidHom.natCard_bisetRightOrbits_partialGraph` computes the augmentation of
  this orbit in the Burnside module.
* `TauCeti.IsRightFreeBisetWithFiniteRightOrbits` is the class of right-free bisets with
  finitely many right orbits, `TauCeti.BisetRightOrbits`. When `H` is finite these are the finite
  right-free bisets (`TauCeti.isRightFreeBisetWithFiniteRightOrbits_iff_of_finite`). The
  class is closed under finite disjoint unions and invariant subsets, and contains the coset space
  of a graph exactly when the domain has finite index
  (`MonoidHom.isRightFreeBisetWithFiniteRightOrbits_quotient_partialGraph_iff`).
* `TauCeti.IsRightFreeBisetWithFiniteRightOrbits.exists_equiv_fin_prod`: every such biset is
  isomorphic to one carried by a standard set `Fin n × H`.

The classification uses Tau Ceti's `TauCeti.quotientStabilizerEquiv` and applies
without finiteness assumptions.

## References

* W. Dwyer, E. Friedlander and S. Mitchell, *The generalized Burnside ring and the
  K-theory of a ring with roots of unity*, K-Theory 6 (1992), §2.
-/

public section

open MulAction
open scoped Pointwise

variable {G H : Type*} [Group G] [Group H] {K L : Subgroup G}

namespace MonoidHom

/-- The second factor acts freely on a graph coset space. -/
theorem isCancelSMul_quotient_partialGraph (φ : K →* H) :
    letI := MulAction.compHom ((G × H) ⧸ φ.partialGraph) (inr G H)
    IsCancelSMul H ((G × H) ⧸ φ.partialGraph) := by
  let := MulAction.compHom ((G × H) ⧸ φ.partialGraph) (inr G H)
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro h q
  obtain ⟨⟨a, b⟩, rfl⟩ := QuotientGroup.mk_surjective q
  rw [compHom_smul_def (inr G H), TauCeti.smul_quotientGroup_mk_eq_self_iff]
  intro hm
  have hb : ((1 : G), b⁻¹ * h * b) ∈ φ.partialGraph := by
    simpa [Prod.mk_mul_mk] using hm
  have he := one_mk_mem_partialGraph_iff.mp hb
  simpa [mul_assoc, inv_mul_eq_iff_eq_mul] using he

/-- Isomorphism of graph coset bisets amounts to carrying one domain onto the other
by conjugation and intertwining the two homomorphisms up to conjugation in `H`. -/
theorem exists_equiv_quotient_partialGraph_iff (φ : K →* H) (ψ : L →* H) :
    (∃ e : (G × H) ⧸ φ.partialGraph ≃ (G × H) ⧸ ψ.partialGraph,
      ∀ (a : G × H) x, e (a • x) = a • e x) ↔
    ∃ (g : G) (h : H) (hg : ∀ x : G, g * x * g⁻¹ ∈ K ↔ x ∈ L),
      ∀ x : L, φ ⟨g * x.val * g⁻¹, (hg _).mpr x.property⟩ = h * ψ x * h⁻¹ := by
  rw [Subgroup.exists_equiv_quotient_iff_mem_orbit, mem_orbit_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨⟨g, h⟩, rfl⟩ := ConjAct.toConjAct.surjective c
    have hc' := Subgroup.eq_conjAct_smul_iff.mp hc.symm
    have hg : ∀ x : G, g * x * g⁻¹ ∈ K ↔ x ∈ L := by
      have hdom := congrArg (fun S : Subgroup (G × H) ↦ S.map (fst G H)) hc.symm
      rw [Subgroup.conjAct_smul_eq_map, Subgroup.map_map_conj, map_fst_partialGraph,
        map_fst_partialGraph, ← Subgroup.conjAct_smul_eq_map] at hdom
      exact Subgroup.eq_conjAct_smul_iff.mp hdom
    refine ⟨g, h, hg, fun x ↦ ?_⟩
    exact (mem_partialGraph_iff.mp ((hc' (x.val, ψ x)).mpr
      (mem_partialGraph_iff.mpr ⟨x.property, rfl⟩))).choose_spec
  · rintro ⟨g, h, hg, hφ⟩
    refine ⟨ConjAct.toConjAct (g, h), Eq.symm (Subgroup.eq_conjAct_smul_iff.mpr ?_)⟩
    rintro ⟨x, y⟩
    simp only [mem_partialGraph_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
    by_cases hx : x ∈ L
    · simp [hx, (hg x).mpr hx, hφ ⟨x, hx⟩]
    · simp [hx, hg]

end MonoidHom

namespace TauCeti

/-- A point with trivial right stabilizer has a graph subgroup as its full stabilizer. -/
theorem exists_stabilizer_eq_partialGraph (G H : Type*) [Group G] [Group H]
    {X : Type*} [MulAction (G × H) X] (x : X)
    (hf : letI := MulAction.compHom X (MonoidHom.inr G H)
          stabilizer H x = ⊥) :
    ∃ (K : Subgroup G) (φ : K →* H), stabilizer (G × H) x = φ.partialGraph := by
  let := MulAction.compHom X (MonoidHom.inr G H)
  exact (stabilizer (G × H) x).exists_eq_partialGraph_iff.mpr
    fun h hh ↦ by
      have hm : h ∈ stabilizer H x := by
        simpa only [mem_stabilizer_iff, compHom_smul_def, MonoidHom.inr_apply] using hh
      rwa [hf, Subgroup.mem_bot] at hm

/-- Decompose a right-free biset into graph coset spaces, indexed by its actual
orbits. With a representative chosen for each orbit, the equivalence takes the
identity coset in that summand to the chosen representative. -/
theorem exists_equiv_sigma_quotient_partialGraph (G H : Type*) [Group G] [Group H]
    {X : Type*} [MulAction (G × H) X]
    (hf : letI := MulAction.compHom X (MonoidHom.inr G H)
          IsCancelSMul H X)
    {r : orbitRel.Quotient (G × H) X → X} (hr : ∀ i, Quotient.mk'' (r i) = i) :
    ∃ (K : orbitRel.Quotient (G × H) X → Subgroup G) (φ : ∀ i, K i →* H)
      (e : (Σ i, (G × H) ⧸ (φ i).partialGraph) ≃ X),
      (∀ i a, e ⟨i, QuotientGroup.mk a⟩ = a • r i) ∧
        ∀ (a : G × H) q, e (a • q) = a • e q := by
  let := MulAction.compHom X (MonoidHom.inr G H)
  choose K φ hφ using fun i ↦
    exists_stabilizer_eq_partialGraph G H (r i) (IsCancelSMul.stabilizer_eq_bot (r i))
  let S := fun i ↦ stabilizer (G × H) (r i)
  have he : ∃ e : (Σ i, (G × H) ⧸ S i) ≃ X,
      (∀ i a, e ⟨i, QuotientGroup.mk a⟩ = a • r i) ∧
        ∀ (a : G × H) q, e (a • q) = a • e q := by
    have hb : Function.Bijective fun i ↦ (Quotient.mk'' (r i) : orbitRel.Quotient (G × H) X) := by
      rw [funext hr]
      exact Function.bijective_id
    exact ⟨MulAction.sigmaQuotientStabilizerEquiv _ hb,
      MulAction.sigmaQuotientStabilizerEquiv_mk _ hb,
      MulAction.sigmaQuotientStabilizerEquiv_smul _ hb⟩
  have hs : S = fun i ↦ (φ i).partialGraph := funext hφ
  rw [hs] at he
  exact ⟨K, φ, he⟩

/-- Every transitive right-free biset is a graph orbit. The identity coset may be sent
to any prescribed point, and the converse needs only the equivariant bijection. -/
theorem exists_equiv_quotient_partialGraph_iff (G H : Type*) [Group G] [Group H]
    {X : Type*} [MulAction (G × H) X] (x : X) :
    letI := MulAction.compHom X (MonoidHom.inr G H)
    (∃ (K : Subgroup G) (φ : K →* H) (e : (G × H) ⧸ φ.partialGraph ≃ X),
      e (QuotientGroup.mk 1) = x ∧ ∀ (a : G × H) q, e (a • q) = a • e q) ↔
      IsPretransitive (G × H) X ∧ IsCancelSMul H X := by
  let := MulAction.compHom X (MonoidHom.inr G H)
  constructor
  · rintro ⟨K, φ, e, -, he⟩
    let F : ((G × H) ⧸ φ.partialGraph) →[G × H] X := ⟨e, he⟩
    refine ⟨IsPretransitive.of_surjective_map (f := F) e.surjective inferInstance, ?_⟩
    let := MulAction.compHom ((G × H) ⧸ φ.partialGraph) (MonoidHom.inr G H)
    have := φ.isCancelSMul_quotient_partialGraph
    let f : ((G × H) ⧸ φ.partialGraph) →[H] X := ⟨e, fun h ↦ he (MonoidHom.inr G H h)⟩
    exact MulActionHom.isCancelSMul Function.injective_id
      (f.inverse e.symm e.left_inv e.right_inv)
  · rintro ⟨ht, hf⟩
    obtain ⟨K, φ, hφ⟩ :=
      exists_stabilizer_eq_partialGraph G H x (IsCancelSMul.stabilizer_eq_bot x)
    have h : ∃ e : (G × H) ⧸ stabilizer (G × H) x ≃ X,
        e (QuotientGroup.mk 1) = x ∧ ∀ (a : G × H) q, e (a • q) = a • e q :=
      ⟨quotientStabilizerEquiv _ x, by simp [quotientStabilizerEquiv_mk],
        quotientStabilizerEquiv_smul _ x⟩
    exact ⟨K, φ, hφ ▸ h⟩

end TauCeti

namespace MonoidHom

open TauCeti

variable (φ : K →* H)

attribute [local instance] Subgroup.rightMulAction

/-- Equality of graph cosets in the coordinates of the balanced product. -/
theorem quotient_partialGraph_mk_eq_iff (g g' : G) (h h' : H) :
    ((g, h⁻¹) : (G × H) ⧸ φ.partialGraph) = (g', h'⁻¹) ↔
      ∃ k : K, g' * k.val = g ∧ h' = φ k * h := by
  rw [eq_comm, QuotientGroup.eq, mem_partialGraph_iff]
  simp only [Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, inv_inv]
  constructor
  · rintro ⟨hk, he⟩
    exact ⟨⟨_, hk⟩, mul_inv_cancel_left _ _, by rw [he, inv_mul_cancel_right]⟩
  · rintro ⟨k, rfl, rfl⟩
    simp [k.property]

/-- The balanced product of `G` and `H` over `K`, with `K` acting on `H` through `φ`,
is the coset space of the graph. The second coordinate is inverted to convert
right translations into a left action. -/
noncomputable def bisetProductEquivQuotientPartialGraph :
    letI := MulAction.compHom H φ
    BisetProduct K G H ≃ (G × H) ⧸ φ.partialGraph := by
  letI := MulAction.compHom H φ
  let f (g : G) (h : H) : (G × H) ⧸ φ.partialGraph := QuotientGroup.mk (g, h⁻¹)
  -- Both restricted actions reduce to multiplication via the inclusion and φ.
  have hf : ∀ (k : K) g h, f (MulOpposite.op k • g) h = f g (k • h) :=
    fun k g h ↦ (φ.quotient_partialGraph_mk_eq_iff _ _ _ _).mpr ⟨k, rfl, rfl⟩
  refine Equiv.ofBijective (BisetProduct.lift f hf) ⟨?_, ?_⟩
  · intro x y
    induction x using BisetProduct.ind with
    | h g h =>
      induction y using BisetProduct.ind with
      | h g' h' =>
        rw [BisetProduct.lift_mk, BisetProduct.lift_mk, BisetProduct.mk_eq_mk_iff]
        exact (φ.quotient_partialGraph_mk_eq_iff g g' h h').mp
  · intro q
    obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨BisetProduct.mk K g h⁻¹, by simp [f]⟩

@[simp]
theorem bisetProductEquivQuotientPartialGraph_mk (g : G) (h : H) :
    letI := MulAction.compHom H φ
    φ.bisetProductEquivQuotientPartialGraph (BisetProduct.mk K g h) =
      QuotientGroup.mk (g, h⁻¹) := by
  let := MulAction.compHom H φ
  -- Reduce the forward projection of Equiv.ofBijective to the balanced lift.
  dsimp only [bisetProductEquivQuotientPartialGraph]
  exact BisetProduct.lift_mk _ _ _ _

@[simp]
theorem bisetProductEquivQuotientPartialGraph_symm_mk (g : G) (h : H) :
    letI := MulAction.compHom H φ
    φ.bisetProductEquivQuotientPartialGraph.symm (QuotientGroup.mk (g, h)) =
      BisetProduct.mk K g h⁻¹ := by
  rw [Equiv.symm_apply_eq, bisetProductEquivQuotientPartialGraph_mk, inv_inv]

/-- The comparison intertwines the residual translations with the product action.
The inverse in the right translation accounts for the left action of `H` on cosets. -/
theorem bisetProductEquivQuotientPartialGraph_smul (g : G) (h : H) :
    letI := MulAction.compHom H φ
    letI := K.rightMulAction_smulCommClass
    letI := φ.compHom_smulCommClass_op
    ∀ x : BisetProduct K G H,
      φ.bisetProductEquivQuotientPartialGraph (g • MulOpposite.op h⁻¹ • x) =
        (g, h) • φ.bisetProductEquivQuotientPartialGraph x := by
  let := MulAction.compHom H φ
  let := K.rightMulAction_smulCommClass
  let := φ.compHom_smulCommClass_op
  intro x
  induction x using BisetProduct.ind with
  | h a b =>
    rw [BisetProduct.op_smul_mk, BisetProduct.smul_mk, op_smul_eq_mul, smul_eq_mul]
    simp [MulAction.Quotient.smul_mk, smul_eq_mul, Prod.mk_mul_mk]

end MonoidHom

namespace TauCeti

section RightOrbits

variable (G H : Type*) [Monoid G] [Group H]

/-- The space of right orbits of a biset: the orbits of the second factor of `G × H`. -/
def BisetRightOrbits (X : Type*) [MulAction (G × H) X] : Type _ :=
  letI := MulAction.compHom X (MonoidHom.inr G H)
  orbitRel.Quotient H X

namespace BisetRightOrbits

variable {X Y : Type*} [MulAction (G × H) X] [MulAction (G × H) Y]

/-- The right orbit of a point of a biset. -/
def mk (x : X) : BisetRightOrbits G H X :=
  letI := MulAction.compHom X (MonoidHom.inr G H)
  (Quotient.mk'' x : orbitRel.Quotient H X)

/-- Every right orbit is the right orbit of a point. -/
theorem mk_surjective : Function.Surjective (mk G H (X := X)) :=
  Quotient.mk''_surjective

variable {G H}

/-- Two points have the same right orbit exactly when the second factor moves one to the
other. -/
theorem mk_eq_mk_iff {x y : X} :
    mk G H x = mk G H y ↔ ∃ h : H, ((1 : G), h) • y = x :=
  let := MulAction.compHom X (MonoidHom.inr G H)
  Quotient.eq''.trans (orbitRel_apply.trans mem_orbit_iff)

section lift

variable {α : Type*} (f : X → α) (hf : ∀ (h : H) (x : X), f (((1 : G), h) • x) = f x)

/-- A function on a biset that is invariant under the second factor descends to the right
orbits. -/
def lift : BisetRightOrbits G H X → α :=
  letI := MulAction.compHom X (MonoidHom.inr G H)
  MulAction.orbitRelQuotientLift f hf

@[simp]
theorem lift_mk (x : X) : lift f hf (mk G H x) = f x :=
  let := MulAction.compHom X (MonoidHom.inr G H)
  MulAction.orbitRelQuotientLift_mk x

/-- A function on the right orbits is the one induced by `f` exactly when it sends the right orbit
of every point `x` to `f x`. -/
theorem eq_lift_iff {g : BisetRightOrbits G H X → α} :
    g = lift f hf ↔ ∀ x, g (mk G H x) = f x := by
  rw [← (mk_surjective G H).injective_comp_right.eq_iff, funext_iff]
  simp

end lift

/-- A bijection of bisets that is equivariant for the second factor induces a bijection of right
orbits. -/
def congr (e : X ≃ Y) (he : ∀ (h : H) x, e (((1 : G), h) • x) = ((1 : G), h) • e x) :
    BisetRightOrbits G H X ≃ BisetRightOrbits G H Y :=
  letI := MulAction.compHom X (MonoidHom.inr G H)
  letI := MulAction.compHom Y (MonoidHom.inr G H)
  MulAction.orbitRelQuotientCongr (.refl H) e he

@[simp]
theorem congr_mk (e : X ≃ Y) (he : ∀ (h : H) x, e (((1 : G), h) • x) = ((1 : G), h) • e x)
    (x : X) :
    congr e he (mk G H x) = mk G H (e x) :=
  let := MulAction.compHom X (MonoidHom.inr G H)
  let := MulAction.compHom Y (MonoidHom.inr G H)
  MulAction.orbitRelQuotientCongr_mk (.refl H) e he x

@[simp]
theorem congr_symm_mk (e : X ≃ Y) (he : ∀ (h : H) x, e (((1 : G), h) • x) = ((1 : G), h) • e x)
    (y : Y) :
    (congr e he).symm (mk G H y) = mk G H (e.symm y) :=
  let := MulAction.compHom X (MonoidHom.inr G H)
  let := MulAction.compHom Y (MonoidHom.inr G H)
  MulAction.orbitRelQuotientCongr_symm_mk (.refl H) e he y

/-- The right orbits of a disjoint union are those of the two summands. -/
def sumEquiv :
    BisetRightOrbits G H (X ⊕ Y) ≃ BisetRightOrbits G H X ⊕ BisetRightOrbits G H Y :=
  letI := MulAction.compHom X (MonoidHom.inr G H)
  letI := MulAction.compHom Y (MonoidHom.inr G H)
  MulAction.orbitRelQuotientSumEquiv

@[simp]
theorem sumEquiv_mk (x : X ⊕ Y) : sumEquiv (mk G H x) = x.map (mk G H) (mk G H) :=
  let := MulAction.compHom X (MonoidHom.inr G H)
  let := MulAction.compHom Y (MonoidHom.inr G H)
  MulAction.orbitRelQuotientSumEquiv_mk x

@[simp]
theorem sumEquiv_symm_inl_mk (x : X) :
    (sumEquiv (Y := Y)).symm (.inl (mk G H x)) = mk G H (.inl x) :=
  let := MulAction.compHom X (MonoidHom.inr G H)
  let := MulAction.compHom Y (MonoidHom.inr G H)
  MulAction.orbitRelQuotientSumEquiv_symm_inl_mk x

@[simp]
theorem sumEquiv_symm_inr_mk (y : Y) :
    (sumEquiv (X := X)).symm (.inr (mk G H y)) = mk G H (.inr y) :=
  let := MulAction.compHom X (MonoidHom.inr G H)
  let := MulAction.compHom Y (MonoidHom.inr G H)
  MulAction.orbitRelQuotientSumEquiv_symm_inr_mk y

/-- The right orbits of an indexed disjoint union are those of the summands. -/
def sigmaEquiv {ι : Type*} {Z : ι → Type*} [∀ i, MulAction (G × H) (Z i)] :
    BisetRightOrbits G H (Σ i, Z i) ≃ Σ i, BisetRightOrbits G H (Z i) :=
  letI := fun i ↦ MulAction.compHom (Z i) (MonoidHom.inr G H)
  MulAction.orbitRelQuotientSigmaEquiv

@[simp]
theorem sigmaEquiv_mk {ι : Type*} {Z : ι → Type*} [∀ i, MulAction (G × H) (Z i)]
    (z : Σ i, Z i) : sigmaEquiv (mk G H z) = ⟨z.1, mk G H z.2⟩ :=
  let := fun i ↦ MulAction.compHom (Z i) (MonoidHom.inr G H)
  MulAction.orbitRelQuotientSigmaEquiv_mk z

@[simp]
theorem sigmaEquiv_symm_mk {ι : Type*} {Z : ι → Type*} [∀ i, MulAction (G × H) (Z i)]
    (i : ι) (z : Z i) : (sigmaEquiv (Z := Z)).symm ⟨i, mk G H z⟩ = mk G H ⟨i, z⟩ :=
  let := fun i ↦ MulAction.compHom (Z i) (MonoidHom.inr G H)
  MulAction.orbitRelQuotientSigmaEquiv_symm_mk i z

end BisetRightOrbits

/-- A right-free biset with finitely many right orbits. The biset itself is infinite if `H` is
infinite and the biset is nonempty. For finite `H` the condition says that the biset is finite and
right-free, see `TauCeti.isRightFreeBisetWithFiniteRightOrbits_iff_of_finite`. -/
class IsRightFreeBisetWithFiniteRightOrbits (X : Type*) [MulAction (G × H) X] : Prop where
  /-- The second factor acts freely. -/
  protected isCancelSMul :
    letI := MulAction.compHom X (MonoidHom.inr G H)
    IsCancelSMul H X
  /-- There are finitely many right orbits. -/
  protected finite_rightOrbits : Finite (BisetRightOrbits G H X)

attribute [instance] IsRightFreeBisetWithFiniteRightOrbits.finite_rightOrbits

variable {G H} {X Y : Type*} [MulAction (G × H) X] [MulAction (G × H) Y]

/-- The defining conditions, with freeness stated through the action of `G × H`. -/
theorem isRightFreeBisetWithFiniteRightOrbits_iff :
    IsRightFreeBisetWithFiniteRightOrbits G H X ↔
      (∀ (h : H) (x : X), ((1 : G), h) • x = x → h = 1) ∧ Finite (BisetRightOrbits G H X) := by
  let := MulAction.compHom X (MonoidHom.inr G H)
  have key : IsCancelSMul H X ↔ ∀ (h : H) (x : X), ((1 : G), h) • x = x → h = 1 := by
    simp only [isCancelSMul_iff_eq_one_of_smul_eq, compHom_smul_def, MonoidHom.inr_apply]
  exact ⟨fun h ↦ ⟨key.mp h.isCancelSMul, h.finite_rightOrbits⟩, fun h ↦ ⟨key.mpr h.1, h.2⟩⟩

/-- The condition passes to the source of an injective map that is equivariant for the second
factor. -/
theorem _root_.Function.Injective.isRightFreeBisetWithFiniteRightOrbits
    [IsRightFreeBisetWithFiniteRightOrbits G H Y] {f : X → Y} (hf : Function.Injective f)
    (he : ∀ (h : H) x, f (((1 : G), h) • x) = ((1 : G), h) • f x) :
    IsRightFreeBisetWithFiniteRightOrbits G H X := by
  obtain ⟨hfree, hfin⟩ := isRightFreeBisetWithFiniteRightOrbits_iff.mp
    ‹IsRightFreeBisetWithFiniteRightOrbits G H Y›
  refine isRightFreeBisetWithFiniteRightOrbits_iff.mpr
    ⟨fun h x hx ↦ hfree h (f x) (by rw [← he, hx]), ?_⟩
  let := MulAction.compHom X (MonoidHom.inr G H)
  let := MulAction.compHom Y (MonoidHom.inr G H)
  -- `BisetRightOrbits` is by definition the orbit space of the second factor.
  have : Finite (orbitRel.Quotient H Y) := hfin
  let g : X →[H] Y := ⟨f, he⟩
  exact .of_injective _ (g.orbitRelQuotientMap_injective hf Function.surjective_id)

namespace IsRightFreeBisetWithFiniteRightOrbits

/-- An element of the second factor that fixes a point is trivial. -/
theorem eq_one_of_smul_eq [IsRightFreeBisetWithFiniteRightOrbits G H X] {h : H} {x : X}
    (hx : ((1 : G), h) • x = x) : h = 1 :=
  (isRightFreeBisetWithFiniteRightOrbits_iff.mp ‹_›).1 h x hx

instance of_isEmpty [IsEmpty X] : IsRightFreeBisetWithFiniteRightOrbits G H X :=
  isRightFreeBisetWithFiniteRightOrbits_iff.mpr ⟨fun _ x ↦ isEmptyElim x,
    .of_surjective _ (BisetRightOrbits.mk_surjective G H)⟩

instance sum [IsRightFreeBisetWithFiniteRightOrbits G H X]
    [IsRightFreeBisetWithFiniteRightOrbits G H Y] :
    IsRightFreeBisetWithFiniteRightOrbits G H (X ⊕ Y) := by
  refine isRightFreeBisetWithFiniteRightOrbits_iff.mpr
    ⟨?_, .of_equiv _ BisetRightOrbits.sumEquiv.symm⟩
  rintro h (x | y) hx
  · exact eq_one_of_smul_eq (Sum.inl_injective hx)
  · exact eq_one_of_smul_eq (Sum.inr_injective hx)

instance sigma {ι : Type*} [Finite ι] {Z : ι → Type*} [∀ i, MulAction (G × H) (Z i)]
    [∀ i, IsRightFreeBisetWithFiniteRightOrbits G H (Z i)] :
    IsRightFreeBisetWithFiniteRightOrbits G H (Σ i, Z i) := by
  refine isRightFreeBisetWithFiniteRightOrbits_iff.mpr
    ⟨?_, .of_equiv _ BisetRightOrbits.sigmaEquiv.symm⟩
  rintro h ⟨i, x⟩ hx
  exact eq_one_of_smul_eq (sigma_mk_injective hx)

end IsRightFreeBisetWithFiniteRightOrbits

/-- The underlying set of a right-free biset is a product of its right orbits with `H`. -/
theorem BisetRightOrbits.nonempty_equiv_prod
    (hf : letI := MulAction.compHom X (MonoidHom.inr G H)
          IsCancelSMul H X) :
    Nonempty (X ≃ BisetRightOrbits G H X × H) := by
  let := MulAction.compHom X (MonoidHom.inr G H)
  have := hf
  exact ⟨selfEquivOrbitsQuotientProd fun x ↦ IsCancelSMul.stabilizer_eq_bot x⟩

variable (G H X) in
/-- A right-free biset with finitely many right orbits is isomorphic to one carried by a standard
set `Fin n × H`. In particular it is isomorphic to one in the universe of `H`. -/
theorem IsRightFreeBisetWithFiniteRightOrbits.exists_equiv_fin_prod
    [IsRightFreeBisetWithFiniteRightOrbits G H X] :
    ∃ (n : ℕ) (_ : MulAction (G × H) (Fin n × H))
      (_ : IsRightFreeBisetWithFiniteRightOrbits G H (Fin n × H)) (e : X ≃ Fin n × H),
      ∀ (a : G × H) x, e (a • x) = a • e x := by
  obtain ⟨e⟩ := BisetRightOrbits.nonempty_equiv_prod (G := G) (H := H) (X := X)
    IsRightFreeBisetWithFiniteRightOrbits.isCancelSMul
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (BisetRightOrbits G H X)
  let t := e.trans (f.prodCongr (.refl H))
  let := t.symm.mulAction (G × H)
  have ht (a : G × H) (x : X) : t (a • x) = a • t x := by simp [Equiv.smul_def]
  exact ⟨n, _, t.symm.injective.isRightFreeBisetWithFiniteRightOrbits
    fun h x ↦ t.symm_apply_eq.mpr (by simp [ht]), t, ht⟩

/-- For finite `H`, a right-free biset has finitely many right orbits exactly when it is finite. -/
theorem isRightFreeBisetWithFiniteRightOrbits_iff_of_finite [Finite H] :
    IsRightFreeBisetWithFiniteRightOrbits G H X ↔
      (∀ (h : H) (x : X), ((1 : G), h) • x = x → h = 1) ∧ Finite X := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ h.eq_one_of_smul_eq, ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨e⟩ := BisetRightOrbits.nonempty_equiv_prod h.isCancelSMul
    exact .of_equiv _ e.symm
  · have := h.2
    exact isRightFreeBisetWithFiniteRightOrbits_iff.mpr
      ⟨h.1, .of_surjective _ (BisetRightOrbits.mk_surjective G H)⟩

end RightOrbits

end TauCeti

namespace MonoidHom

open TauCeti

/-- The number of right orbits of the transitive biset for `φ` is the index of its
domain. Both sides use zero for an infinite orbit space. -/
@[simp]
theorem natCard_bisetRightOrbits_partialGraph (φ : K →* H) :
    Nat.card (BisetRightOrbits G H ((G × H) ⧸ φ.partialGraph)) = K.index :=
  -- `BisetRightOrbits` is by definition the orbit space that the equivalence describes.
  (Nat.card_congr φ.partialGraph.orbitRelQuotientInrEquiv).trans <| by
    rw [map_fst_partialGraph, Subgroup.index_eq_card]

/-- The graph coset biset of `φ : K →* H` has finitely many right orbits exactly when `K`
has finite index in `G`. -/
theorem isRightFreeBisetWithFiniteRightOrbits_quotient_partialGraph_iff (φ : K →* H) :
    IsRightFreeBisetWithFiniteRightOrbits G H ((G × H) ⧸ φ.partialGraph) ↔ K.FiniteIndex := by
  have e := φ.partialGraph.orbitRelQuotientInrEquiv
  rw [map_fst_partialGraph] at e
  rw [Subgroup.finiteIndex_iff_finite_quotient, ← e.finite_iff]
  exact ⟨fun h ↦ h.finite_rightOrbits, fun h ↦ ⟨φ.isCancelSMul_quotient_partialGraph, h⟩⟩

instance isRightFreeBisetWithFiniteRightOrbits_quotient_partialGraph (φ : K →* H) [K.FiniteIndex] :
    IsRightFreeBisetWithFiniteRightOrbits G H ((G × H) ⧸ φ.partialGraph) :=
  φ.isRightFreeBisetWithFiniteRightOrbits_quotient_partialGraph_iff.mpr ‹_›

end MonoidHom

namespace TauCeti

variable {X : Type*} [MulAction (G × H) X]

variable (G H X) in
/-- Every orbit of a biset is a union of right orbits, so finitely many right orbits leave
finitely many orbits. -/
theorem BisetRightOrbits.finite_orbitRelQuotient [Finite (BisetRightOrbits G H X)] :
    Finite (orbitRel.Quotient (G × H) X) := by
  let := MulAction.compHom X (MonoidHom.inr G H)
  -- `BisetRightOrbits` is by definition the orbit space of the second factor.
  have : Finite (orbitRel.Quotient H X) := ‹Finite (BisetRightOrbits G H X)›
  let f : X →ₑ[MonoidHom.inr G H] X := ⟨id, compHom_smul_def (MonoidHom.inr G H)⟩
  exact .of_surjective _ (f.orbitRelQuotientMap_surjective Function.surjective_id)

/-- The stabilizer of a point of a right-free biset with finitely many right orbits is the
graph of a homomorphism on a subgroup of finite index. -/
theorem IsRightFreeBisetWithFiniteRightOrbits.exists_stabilizer_eq_partialGraph
    [IsRightFreeBisetWithFiniteRightOrbits G H X] (x : X) :
    ∃ (K : Subgroup G) (φ : K →* H), K.FiniteIndex ∧ stabilizer (G × H) x = φ.partialGraph := by
  let := MulAction.compHom X (MonoidHom.inr G H)
  have := IsRightFreeBisetWithFiniteRightOrbits.isCancelSMul (G := G) (H := H) (X := X)
  obtain ⟨K, φ, hφ⟩ :=
    TauCeti.exists_stabilizer_eq_partialGraph G H x (IsCancelSMul.stabilizer_eq_bot x)
  refine ⟨K, φ, φ.isRightFreeBisetWithFiniteRightOrbits_quotient_partialGraph_iff.mp ?_, hφ⟩
  rw [← hφ]
  exact (injective_ofQuotientStabilizer (G × H) x).isRightFreeBisetWithFiniteRightOrbits
    fun h ↦ ofQuotientStabilizer_smul (G × H) x (1, h)

end TauCeti
