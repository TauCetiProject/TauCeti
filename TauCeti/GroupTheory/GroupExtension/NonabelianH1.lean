/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Splittings and nonabelian first cohomology

Fix a splitting `s` of a group extension `1 → N → E → G → 1`. Conjugation by `s` makes `N` a
`G`-group. Every other splitting `t` is uniquely of the form `g ↦ S.inl (f g) * s g`, where the
difference `f g`, the element of `N` that `S.inl` sends to `t g * (s g)⁻¹`, is a nonabelian
`1`-cocycle. Kernel conjugacy of splittings corresponds exactly to cohomology of these cocycles
(`GroupExtension.Splitting.isConj_iff_exists_sectionDiff_eq`), so the `N`-conjugacy classes of
splittings form the pointed set `H¹(G, N)`, with the class of `s` as base point.

The classification is proved once, for the splittings whose difference with `s` is continuous
(`GroupExtension.Splitting.nonabelianH1EquivOf`), with values in `TauCeti.NonabelianH1`. It
includes all splittings for a discrete quotient `G` and arbitrary topology on `N`
(`GroupExtension.Splitting.nonabelianH1Equiv`).

For continuous splittings, `GroupExtension.Splitting.continuousNonabelianH1EquivOf`
classifies `GroupExtension.ContinuousConjClasses` when a splitting is continuous exactly
when its difference with `s` is continuous. This holds for a semidirect product with
the product topology and its canonical splitting, even for a discontinuous action.
Indeed, the difference is the first coordinate
(`SemidirectProduct.sectionDiff_inr_splitting_apply`), and the second is the identity.

For an extension of topological groups with `S.inl` inducing and `s` continuous, the
criterion holds by continuity of multiplication and inversion
(`GroupExtension.Splitting.continuousNonabelianH1Equiv`). This applies to profinite
extensions such as the extension
`1 → π₁(X_{k^s}) → π₁(X) → Gal(k^s/k) → 1` of étale fundamental groups of a geometrically
connected variety `X` over a field `k`: its continuous sections up to conjugation by the geometric
fundamental group are classified by continuous Galois cohomology with coefficients in
`π₁(X_{k^s})`, acted on through a reference section. A class is the base point exactly when the
section is conjugate to the reference section
(`GroupExtension.Splitting.mk_toCocycleOf_eq_one_iff`), and the classification is natural
for homomorphisms of extensions over the identity of `G`
(`GroupExtension.Splitting.map_continuousNonabelianH1Equiv_mk`).

The action is supplied explicitly with its agreement with conjugation by the reference splitting.
No commutativity of the kernel is assumed, and the reference splitting is essential: a general
nonsplit extension does not provide an action of the quotient on its kernel.

## Main definitions

* `GroupExtension.Splitting.toCocycleOf`: the difference cocycle `g ↦ t g * (s g)⁻¹` of a
  splitting relative to the reference splitting, given that the difference is continuous.
* `GroupExtension.Splitting.ofCocycle`: the splitting `g ↦ S.inl (f g) * s g` of a cocycle `f`.
* `GroupExtension.ContinuousConjClasses`: the kernel-conjugacy classes of continuous splittings.
* `GroupExtension.Splitting.nonabelianH1EquivOf`: the classification by `H¹(G, N)`, specialized
  to a discrete quotient in `GroupExtension.Splitting.nonabelianH1Equiv`.
* `GroupExtension.Splitting.continuousNonabelianH1EquivOf` classifies continuous splittings
  when continuity is detected on differences. The case of an inducing kernel inclusion is
  `GroupExtension.Splitting.continuousNonabelianH1Equiv`.

## Main results

* `GroupExtension.Splitting.isConj_iff_exists_sectionDiff_eq`: kernel conjugacy of splittings is
  the cohomology relation of their differences with the reference splitting.
* `GroupExtension.Splitting.mk_toCocycleOf_eq_one_iff`: the class of a splitting is the base
  point exactly when it is conjugate to the reference splitting.
* `GroupExtension.Splitting.map_toCocycleOf` and
  `GroupExtension.Splitting.map_continuousNonabelianH1Equiv_mk`: naturality of the difference
  cocycle and of the classification.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.
* G. Karpilovsky, *Projective Representations of Finite Groups*, Marcel Dekker, 1985.
* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1, Proposition 1 and its proof.
* J. Stix, *On cuspidal sections of algebraic fundamental groups*, in *Galois–Teichmüller Theory
  and Arithmetic Geometry*, Adv. Stud. Pure Math. **63** (2012), Appendix A.
-/

public section

namespace SemidirectProduct

variable {Γ H : Type*} [Group Γ] [Group H] {μ : Γ →* MulAut H}

/-- The difference with the canonical splitting reads off the first coordinate. -/
@[simp] theorem sectionDiff_inr_splitting_apply (t : (toGroupExtension μ).Splitting) (g : Γ) :
    TauCeti.GroupExtension.sectionDiff t.toSection (inr_splitting μ).toSection g = (t g).left := by
  have h := TauCeti.GroupExtension.inl_sectionDiff t.toSection (inr_splitting μ).toSection g
  rw [toGroupExtension_inl] at h
  simpa only [left_inl, mul_left, GroupExtension.Splitting.toSection_apply, inr_splitting_apply,
    ← map_inv, left_inr, map_one, mul_one] using congrArg SemidirectProduct.left h

end SemidirectProduct

namespace GroupExtension.Splitting

open TauCeti TauCeti.GroupExtension

variable {N E G : Type*} [Group N] [Group E] [Group G]
  {S : GroupExtension N E G}

section Algebraic

variable [MulDistribMulAction G N] (s : S.Splitting)
  (hact : ∀ g n, g • n = S.conjAct (s g) n)

include hact in
/-- The difference `g ↦ t g * (s g)⁻¹` of a splitting `t` and the reference splitting `s`, read
in `N`, satisfies the cocycle identity for the action of `G` on `N` through `s`. -/
theorem sectionDiff_mul (t : S.Splitting) (g h : G) :
    sectionDiff t.toSection s.toSection (g * h) =
      sectionDiff t.toSection s.toSection g * g • sectionDiff t.toSection s.toSection h := by
  apply S.inl_injective
  simp only [inl_sectionDiff, toSection_apply, map_mul, s.inl_smul hact]
  group

include hact in
/-- Two splittings are `N`-conjugate exactly when their differences with the reference splitting
`s` are related by the cohomology relation for the action of `G` on `N` through `s`. -/
theorem isConj_iff_exists_sectionDiff_eq (t u : S.Splitting) :
    S.IsConj t u ↔ ∃ a : N, ∀ g, sectionDiff u.toSection s.toSection g =
      a⁻¹ * sectionDiff t.toSection s.toSection g * g • a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun g => S.inl_injective ?_⟩
    simp only [inl_sectionDiff, toSection_apply, map_mul, map_inv, s.inl_smul hact]
    rw [congrFun ha g]
    group
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun g => ?_⟩
    have h := congrArg S.inl (ha g)
    simp only [inl_sectionDiff, toSection_apply, map_mul, map_inv, s.inl_smul hact] at h
    have h' := congrArg (fun x : E => S.inl a * x * s g * (S.inl a)⁻¹) h
    simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
      mul_inv_cancel, mul_one] using h'.symm

include hact in
/-- A homomorphism `φ` of extensions over the identity of `G`, restricting to `φN` on the
kernels, that carries the reference splitting `s` to the reference splitting `s'` is equivariant
on the kernels, for the actions through `s` and `s'`. -/
theorem map_smul_of_map_inl {N' E' : Type*} [Group N'] [Group E'] {S' : GroupExtension N' E' G}
    [MulDistribMulAction G N'] {s' : S'.Splitting} (hact' : ∀ g n, g • n = S'.conjAct (s' g) n)
    {φ : E →* E'} (hss' : ∀ g, s' g = φ (s g)) {φN : N →* N'}
    (hφ : ∀ n, φ (S.inl n) = S'.inl (φN n)) (g : G) (n : N) : φN (g • n) = g • φN n := by
  apply S'.inl_injective
  rw [s'.inl_smul hact', ← hφ, s.inl_smul hact, hss', map_mul, map_mul, map_inv, hφ]

end Algebraic

section Cocycle

variable [TopologicalSpace G] [TopologicalSpace N] [MulDistribMulAction G N] (s : S.Splitting)
  (hact : ∀ g n, g • n = S.conjAct (s g) n)

/-- A cocycle changes the reference splitting by left multiplication in the kernel. -/
def ofCocycle (f : NonabelianH1.Cocycle G N) : S.Splitting where
  toFun g := S.inl (f g) * s g
  map_one' := by simp
  map_mul' g h := by
    rw [f.apply_mul, map_mul, s.inl_smul hact, map_mul]
    group
  rightInverse_rightHom g := by simp

@[simp]
theorem ofCocycle_apply (f : NonabelianH1.Cocycle G N) (g : G) :
    s.ofCocycle hact f g = S.inl (f g) * s g := (rfl)

/-- The trivial cocycle preserves the reference splitting. -/
@[simp]
theorem ofCocycle_one : s.ofCocycle hact 1 = s := by
  apply DFunLike.ext
  intro g
  simp

/-- The difference of `s.ofCocycle hact f` with the reference splitting `s` is `f`. -/
@[simp]
theorem sectionDiff_ofCocycle (f : NonabelianH1.Cocycle G N) :
    sectionDiff (s.ofCocycle hact f).toSection s.toSection = f :=
  funext fun g ↦ S.inl_injective (by simp)

/-- The cocycle measuring a splitting `t` relative to the reference splitting `s`, given that their
difference is continuous: its value at `g` is the element of `N` that `S.inl` sends to
`t g * (s g)⁻¹` (`GroupExtension.Splitting.inl_toCocycleOf`). For a discrete quotient the
continuity is `continuous_of_discreteTopology`, and for continuous splittings of an extension of
topological groups it is `GroupExtension.Splitting.continuous_sectionDiff_iff`. -/
noncomputable def toCocycleOf (t : S.Splitting)
    (ht : Continuous (sectionDiff t.toSection s.toSection)) : NonabelianH1.Cocycle G N where
  toFun := sectionDiff t.toSection s.toSection
  continuous_toFun := ht
  map_mul' := s.sectionDiff_mul hact t

/-- Evaluating the cocycle computes the difference of the two splittings in the kernel.
Use this explicitly for calculations in the kernel. In the extension, `inl_toCocycleOf`
simplifies the image to a product in the middle group. -/
theorem toCocycleOf_apply (t : S.Splitting) (ht : Continuous (sectionDiff t.toSection s.toSection))
    (g : G) : s.toCocycleOf hact t ht g = sectionDiff t.toSection s.toSection g :=
  (rfl)

/-- The difference cocycle is characterized by the two splittings in the middle group. -/
@[simp]
theorem inl_toCocycleOf (t : S.Splitting) (ht : Continuous (sectionDiff t.toSection s.toSection))
    (g : G) : S.inl (s.toCocycleOf hact t ht g) = t g * (s g)⁻¹ :=
  inl_sectionDiff t.toSection s.toSection g

/-- The reference splitting corresponds to the trivial cocycle. -/
@[simp]
theorem toCocycleOf_self (hs : Continuous (sectionDiff s.toSection s.toSection)) :
    s.toCocycleOf hact s hs = 1 := by
  ext g
  apply S.inl_injective
  simp

@[simp]
theorem toCocycleOf_ofCocycle (f : NonabelianH1.Cocycle G N)
    (hf : Continuous (sectionDiff (s.ofCocycle hact f).toSection s.toSection)) :
    s.toCocycleOf hact (s.ofCocycle hact f) hf = f := by
  ext g
  apply S.inl_injective
  simp

@[simp]
theorem ofCocycle_toCocycleOf (t : S.Splitting)
    (ht : Continuous (sectionDiff t.toSection s.toSection)) :
    s.ofCocycle hact (s.toCocycleOf hact t ht) = t :=
  DFunLike.ext _ _ fun g ↦ by simp

/-- Cohomology of difference cocycles is exactly kernel conjugacy of splittings. -/
theorem toCocycleOf_equiv_iff (t u : S.Splitting)
    (ht : Continuous (sectionDiff t.toSection s.toSection))
    (hu : Continuous (sectionDiff u.toSection s.toSection)) :
    s.toCocycleOf hact t ht ≈ s.toCocycleOf hact u hu ↔ S.IsConj t u := by
  rw [NonabelianH1.Cocycle.equiv_iff]
  exact (s.isConj_iff_exists_sectionDiff_eq hact t u).symm

/-- The class of the difference cocycle of `t` is the base point exactly when `t` is
`N`-conjugate to the reference splitting `s`. -/
theorem mk_toCocycleOf_eq_one_iff (t : S.Splitting)
    (ht : Continuous (sectionDiff t.toSection s.toSection)) :
    NonabelianH1.mk (s.toCocycleOf hact t ht) = 1 ↔ S.IsConj t s := by
  have hs : Continuous (sectionDiff s.toSection s.toSection) := continuous_const.congr fun g ↦
    S.inl_injective (by simp : S.inl 1 = S.inl (sectionDiff s.toSection s.toSection g))
  rw [← NonabelianH1.mk_one, ← s.toCocycleOf_self hact hs, NonabelianH1.mk_eq_mk_iff]
  exact (s.isConj_iff_exists_sectionDiff_eq hact t s).symm

variable {p : S.Splitting → Prop} (hp : ∀ t, p t ↔ Continuous (sectionDiff t.toSection s.toSection))

/-- The splittings satisfying `p`, a predicate equivalent to continuity of the difference with the
reference splitting `s`, are bijective with the nonabelian cocycles for the action induced by `s`:
a cocycle `f` corresponds to the splitting `g ↦ S.inl (f g) * s g`. -/
noncomputable def cocycleEquivOf : {t : S.Splitting // p t} ≃ NonabelianH1.Cocycle G N where
  toFun t := s.toCocycleOf hact t ((hp t).1 t.property)
  invFun f := ⟨s.ofCocycle hact f, (hp _).2 (s.sectionDiff_ofCocycle hact f ▸ f.continuous)⟩
  left_inv t := Subtype.ext (s.ofCocycle_toCocycleOf hact t _)
  right_inv f := s.toCocycleOf_ofCocycle hact f _

@[simp]
theorem cocycleEquivOf_apply (t : {t : S.Splitting // p t}) :
    s.cocycleEquivOf hact hp t = s.toCocycleOf hact t ((hp t).1 t.property) := (rfl)

@[simp]
theorem coe_cocycleEquivOf_symm_apply (f : NonabelianH1.Cocycle G N) :
    ((s.cocycleEquivOf hact hp).symm f : S.Splitting) = s.ofCocycle hact f := (rfl)

/-- Kernel-conjugacy classes of the splittings satisfying `p`, a predicate equivalent to continuity
of the difference with the reference splitting `s`, are classified by nonabelian `H¹` for the
action induced by `s`. This equivalence does not assert a group structure on `H¹`. -/
noncomputable def nonabelianH1EquivOf :
    Quotient ((IsConj.setoid S).comap (Subtype.val : {t : S.Splitting // p t} → S.Splitting)) ≃
      NonabelianH1 G N where
  toFun := Quotient.lift (fun t ↦ NonabelianH1.mk (s.cocycleEquivOf hact hp t)) fun t u h ↦
    NonabelianH1.mk_eq_mk_iff.2 ((s.isConj_iff_exists_sectionDiff_eq hact _ _).1 h)
  invFun := NonabelianH1.lift (fun f ↦ Quotient.mk _ ((s.cocycleEquivOf hact hp).symm f))
    fun f f' h ↦ Quotient.sound <| (s.toCocycleOf_equiv_iff hact _ _
      ((hp _).1 ((s.cocycleEquivOf hact hp).symm f).property)
      ((hp _).1 ((s.cocycleEquivOf hact hp).symm f').property)).1 (by simpa using h)
  left_inv x := by
    obtain ⟨t, rfl⟩ := Quotient.mk_surjective x
    rw [Quotient.lift_mk, NonabelianH1.lift_mk, _root_.Equiv.symm_apply_apply]
  right_inv x := by
    induction x using NonabelianH1.induction_on with
    | mk f => rw [NonabelianH1.lift_mk, Quotient.lift_mk, _root_.Equiv.apply_symm_apply]

@[simp]
theorem nonabelianH1EquivOf_mk (t : {t : S.Splitting // p t}) :
    s.nonabelianH1EquivOf hact hp (Quotient.mk _ t) =
      NonabelianH1.mk (s.toCocycleOf hact t ((hp t).1 t.property)) := (rfl)

/-- The inverse classification recovers the splitting associated to a representing cocycle. -/
@[simp]
theorem nonabelianH1EquivOf_symm_mk (f : NonabelianH1.Cocycle G N) :
    (s.nonabelianH1EquivOf hact hp).symm (NonabelianH1.mk f) =
      Quotient.mk _ ((s.cocycleEquivOf hact hp).symm f) :=
  NonabelianH1.lift_mk _ _ f

end Cocycle

section Discrete

variable [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace N]
  [MulDistribMulAction G N] (s : S.Splitting)
  (hact : ∀ g n, g • n = S.conjAct (s g) n)

/-- Splittings are bijective with nonabelian cocycles for the action induced by `s`. -/
noncomputable def cocycleEquiv : S.Splitting ≃ NonabelianH1.Cocycle G N :=
  (Equiv.subtypeUnivEquiv fun _ ↦ continuous_of_discreteTopology).symm.trans
    (s.cocycleEquivOf hact fun _ ↦ Iff.rfl)

@[simp]
theorem cocycleEquiv_apply (t : S.Splitting) :
    s.cocycleEquiv hact t = s.toCocycleOf hact t continuous_of_discreteTopology := (rfl)

@[simp]
theorem cocycleEquiv_symm_apply (f : NonabelianH1.Cocycle G N) :
    (s.cocycleEquiv hact).symm f = s.ofCocycle hact f := (rfl)

/-- Kernel-conjugacy classes of splittings are classified by nonabelian `H¹` for the
specified reference splitting. This equivalence does not assert a group structure on `H¹`. -/
noncomputable def nonabelianH1Equiv : S.ConjClasses ≃ NonabelianH1 G N :=
  (Quotient.congr (rb := (IsConj.setoid S).comap Subtype.val)
    (Equiv.subtypeUnivEquiv fun _ ↦ continuous_of_discreteTopology).symm fun _ _ ↦ Iff.rfl).trans
    (s.nonabelianH1EquivOf hact fun _ ↦ Iff.rfl)

@[simp]
theorem nonabelianH1Equiv_mk (t : S.Splitting) :
    s.nonabelianH1Equiv hact (Quotient.mk _ t) =
      NonabelianH1.mk (s.toCocycleOf hact t continuous_of_discreteTopology) := (rfl)

/-- The inverse classification recovers the splitting associated to a representing cocycle. -/
@[simp]
theorem nonabelianH1Equiv_symm_mk (f : NonabelianH1.Cocycle G N) :
    (s.nonabelianH1Equiv hact).symm (NonabelianH1.mk f) =
      Quotient.mk _ (s.ofCocycle hact f) := by
  apply (s.nonabelianH1Equiv hact).injective
  simp

end Discrete

end GroupExtension.Splitting

namespace GroupExtension

variable {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G)
  [TopologicalSpace G] [TopologicalSpace E]

/-- The `N`-conjugacy classes of continuous splittings of an extension of topological groups:
two continuous splittings `t` and `u` lie in one class when
`t g = S.inl n * u g * (S.inl n)⁻¹` for one `n : N` and all `g`, as in
`GroupExtension.ConjClasses`. -/
def ContinuousConjClasses : Type _ :=
  Quotient <| (IsConj.setoid S).comap (Subtype.val : {t : S.Splitting // Continuous t} → _)

namespace ContinuousConjClasses

variable {S}

/-- The class of a continuous splitting. -/
def mk (t : S.Splitting) (ht : Continuous t) : S.ContinuousConjClasses :=
  Quotient.mk _ ⟨t, ht⟩

@[elab_as_elim]
theorem induction_on {motive : S.ContinuousConjClasses → Prop} (x : S.ContinuousConjClasses)
    (mk : ∀ (t : S.Splitting) (ht : Continuous t), motive (mk t ht)) : motive x :=
  Quotient.inductionOn x fun t ↦ mk t.val t.property

/-- Two continuous splittings have the same class exactly when they are `N`-conjugate. -/
theorem mk_eq_mk_iff {t u : S.Splitting} {ht : Continuous t} {hu : Continuous u} :
    mk t ht = mk u hu ↔ S.IsConj t u :=
  Quotient.eq

/-- Define a function on kernel-conjugacy classes of continuous splittings by a function on
continuous splittings that is constant on `N`-conjugacy classes. -/
def lift {β : Sort*} (f : ∀ t : S.Splitting, Continuous t → β)
    (hf : ∀ t u ht hu, S.IsConj t u → f t ht = f u hu) : S.ContinuousConjClasses → β :=
  Quotient.lift (fun t ↦ f t.val t.property) fun t u ↦ hf t.val u.val t.property u.property

@[simp]
theorem lift_mk {β : Sort*} (f : ∀ t : S.Splitting, Continuous t → β)
    (hf : ∀ t u ht hu, S.IsConj t u → f t ht = f u hu) (t : S.Splitting) (ht : Continuous t) :
    lift f hf (mk t ht) = f t ht :=
  (rfl)

end ContinuousConjClasses

end GroupExtension

namespace GroupExtension.Splitting

open TauCeti TauCeti.GroupExtension

variable {N E G : Type*} [Group N] [Group E] [Group G] {S : GroupExtension N E G}

section Continuous

variable [TopologicalSpace G] [TopologicalSpace N] [TopologicalSpace E] [MulDistribMulAction G N]
  (s : S.Splitting) (hact : ∀ g n, g • n = S.conjAct (s g) n)

/-- A continuous cocycle changes a continuous splitting into a continuous splitting. -/
theorem continuous_ofCocycle [ContinuousMul E] (hinl : Continuous S.inl) (hs : Continuous s)
    (f : NonabelianH1.Cocycle G N) : Continuous (s.ofCocycle hact f) :=
  ((hinl.comp f.continuous).mul hs).congr fun g ↦ (s.ofCocycle_apply hact f g).symm

/-- Classify continuous splittings by their difference with a reference splitting whenever
continuity can be tested on this difference. For a semidirect product this uses the product
topology alone, even if the action is discontinuous. -/
noncomputable def continuousNonabelianH1EquivOf
    (hp : ∀ t : S.Splitting, Continuous t ↔ Continuous (sectionDiff t.toSection s.toSection)) :
    S.ContinuousConjClasses ≃ NonabelianH1 G N :=
  s.nonabelianH1EquivOf hact (p := fun t ↦ Continuous t) hp

@[simp]
theorem continuousNonabelianH1EquivOf_mk
    (hp : ∀ t : S.Splitting, Continuous t ↔ Continuous (sectionDiff t.toSection s.toSection))
    (t : S.Splitting) (ht : Continuous t) :
    s.continuousNonabelianH1EquivOf hact hp (ContinuousConjClasses.mk t ht) =
      NonabelianH1.mk (s.toCocycleOf hact t ((hp t).mp ht)) :=
  s.nonabelianH1EquivOf_mk hact hp ⟨t, ht⟩

@[simp]
theorem continuousNonabelianH1EquivOf_symm_mk
    (hp : ∀ t : S.Splitting, Continuous t ↔ Continuous (sectionDiff t.toSection s.toSection))
    (f : NonabelianH1.Cocycle G N) :
    (s.continuousNonabelianH1EquivOf hact hp).symm (NonabelianH1.mk f) =
      ContinuousConjClasses.mk (s.ofCocycle hact f)
        ((hp _).mpr (s.sectionDiff_ofCocycle hact f ▸ f.continuous)) :=
  s.nonabelianH1EquivOf_symm_mk hact hp f

variable [IsTopologicalGroup E] (hinl : Topology.IsInducing S.inl) {s} (hs : Continuous s)

omit [MulDistribMulAction G N] in
include hinl hs in
/-- When `S.inl` is inducing and the reference splitting `s` is continuous, a splitting is
continuous exactly when its difference with `s` is. -/
theorem continuous_sectionDiff_iff {t : S.Splitting} :
    Continuous (sectionDiff t.toSection s.toSection) ↔ Continuous t :=
  ⟨fun h ↦ ((hinl.continuous.comp h).mul hs).congr fun g ↦ by simp,
    fun ht ↦ hinl.continuous_iff.2 <|
      (ht.mul hs.inv).congr fun g ↦ (inl_sectionDiff t.toSection s.toSection g).symm⟩

/-- **Continuous splittings up to kernel conjugacy are classified by continuous nonabelian
`H¹`** of `G` with coefficients in `N`, acted on through the continuous reference splitting `s`.
The class of a continuous splitting `t` goes to the class of its difference cocycle
`g ↦ t g * (s g)⁻¹`, and the class of `s` to the base point. -/
noncomputable def continuousNonabelianH1Equiv : S.ContinuousConjClasses ≃ NonabelianH1 G N :=
  s.continuousNonabelianH1EquivOf hact fun _ ↦ (continuous_sectionDiff_iff hinl hs).symm

@[simp]
theorem continuousNonabelianH1Equiv_mk (t : S.Splitting) (ht : Continuous t) :
    s.continuousNonabelianH1Equiv hact hinl hs (ContinuousConjClasses.mk t ht) =
      NonabelianH1.mk (s.toCocycleOf hact t ((continuous_sectionDiff_iff hinl hs).2 ht)) :=
  (rfl)

/-- The inverse classification recovers the splitting associated to a representing cocycle. -/
@[simp]
theorem continuousNonabelianH1Equiv_symm_mk (f : NonabelianH1.Cocycle G N) :
    (s.continuousNonabelianH1Equiv hact hinl hs).symm (NonabelianH1.mk f) =
      ContinuousConjClasses.mk (s.ofCocycle hact f)
        (s.continuous_ofCocycle hact hinl.continuous hs f) :=
  s.continuousNonabelianH1EquivOf_symm_mk hact _ f

/-- The class of the reference splitting goes to the base point. -/
theorem continuousNonabelianH1Equiv_mk_self :
    s.continuousNonabelianH1Equiv hact hinl hs (ContinuousConjClasses.mk s hs) = 1 := by
  rw [continuousNonabelianH1Equiv_mk, toCocycleOf_self, NonabelianH1.mk_one]

section Map

variable {N' E' : Type*} [Group N'] [Group E'] {S' : GroupExtension N' E' G}
  [TopologicalSpace N'] [TopologicalSpace E'] [MulDistribMulAction G N'] {s' : S'.Splitting}
  (hact' : ∀ g n, g • n = S'.conjAct (s' g) n) {φ : E →* E'} (hss' : ∀ g, s' g = φ (s g))

omit [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace E'] in
include hact hact' hss' in
/-- `GroupExtension.Splitting.map_smul_of_map_inl`, stated as the compatibility of the pair
`(ContinuousMonoidHom.id G, φN)` taken by `TauCeti.NonabelianH1.map`. -/
theorem compatible_of_map_inl (φN : N →ₜ* N') (hφ : ∀ n, φ (S.inl n) = S'.inl (φN n)) (g : G)
    (n : N) : φN (ContinuousMonoidHom.id G g • n) = g • φN n :=
  s.map_smul_of_map_inl hact hact' hss' (φN := φN.toMonoidHom) hφ g n

omit [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace E'] in
/-- **Naturality of the difference cocycle**: if a homomorphism `φ` of extensions over the
identity of `G`, restricting to `φN` on the kernels, carries `s` to `s'` and `t` to `t'`, then
`φN` carries the difference cocycle of `t` relative to `s` to that of `t'` relative to `s'`. -/
theorem map_toCocycleOf (φN : N →ₜ* N') (hφ : ∀ n, φ (S.inl n) = S'.inl (φN n))
    {t : S.Splitting} {t' : S'.Splitting} (ht : Continuous (sectionDiff t.toSection s.toSection))
    (ht' : Continuous (sectionDiff t'.toSection s'.toSection)) (htt' : ∀ g, t' g = φ (t g)) :
    (s.toCocycleOf hact t ht).map (ContinuousMonoidHom.id G) φN
        (s.compatible_of_map_inl hact hact' hss' φN hφ) =
      s'.toCocycleOf hact' t' ht' := by
  ext g
  apply S'.inl_injective
  rw [NonabelianH1.Cocycle.map_apply, ← hφ]
  simp [htt', hss']

variable [IsTopologicalGroup E'] (hinl' : Topology.IsInducing S'.inl) (hs' : Continuous s')

/-- **Naturality of the classification**: a homomorphism of extensions over the identity of `G`
carrying `s` to `s'` and `t` to `t'` sends the class in `H¹(G, N)` of the continuous splitting
`t` to the class in `H¹(G, N')` of `t'`. -/
theorem map_continuousNonabelianH1Equiv_mk (φN : N →ₜ* N')
    (hφ : ∀ n, φ (S.inl n) = S'.inl (φN n)) {t : S.Splitting} {t' : S'.Splitting}
    (ht : Continuous t) (ht' : Continuous t') (htt' : ∀ g, t' g = φ (t g)) :
    NonabelianH1.map (ContinuousMonoidHom.id G) φN
        (s.compatible_of_map_inl hact hact' hss' φN hφ)
        (s.continuousNonabelianH1Equiv hact hinl hs (ContinuousConjClasses.mk t ht)) =
      s'.continuousNonabelianH1Equiv hact' hinl' hs' (ContinuousConjClasses.mk t' ht') := by
  rw [continuousNonabelianH1Equiv_mk, continuousNonabelianH1Equiv_mk, NonabelianH1.map_mk,
    s.map_toCocycleOf hact hact' hss' φN hφ _ _ htt']

end Map

end Continuous

end GroupExtension.Splitting
