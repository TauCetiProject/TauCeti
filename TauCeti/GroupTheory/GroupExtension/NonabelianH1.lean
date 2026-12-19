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

The classification is stated in two settings, both with values in `TauCeti.NonabelianH1`:

* for a discrete quotient `G` and an arbitrary topology on `N`, where every splitting is
  counted (`GroupExtension.Splitting.nonabelianH1Equiv`);
* for an extension of topological groups in which `S.inl` is inducing, where the continuous
  splittings up to kernel conjugacy (`GroupExtension.ContinuousConjClasses`) are classified by
  continuous `H¹(G, N)`, relative to a continuous reference splitting
  (`GroupExtension.Splitting.continuousNonabelianH1Equiv`).

The second form is the one that applies to profinite extensions, such as the extension
`1 → π₁(X_{k^s}) → π₁(X) → Gal(k^s/k) → 1` of étale fundamental groups of a geometrically
connected variety `X` over a field `k`: its continuous sections up to conjugation by the geometric
fundamental group are classified by continuous Galois cohomology with coefficients in
`π₁(X_{k^s})`, acted on through a reference section. A class is the base point exactly when the
section is conjugate to the reference section
(`GroupExtension.Splitting.mk_toCocycleOfContinuous_eq_one_iff`), and the classification is natural
for homomorphisms of extensions over the identity of `G`
(`GroupExtension.Splitting.map_continuousNonabelianH1Equiv_mk`).

The action is supplied explicitly with its agreement with conjugation by the reference splitting.
No commutativity of the kernel is assumed, and the reference splitting is essential: a general
nonsplit extension does not provide an action of the quotient on its kernel.

## Main definitions

* `GroupExtension.Splitting.toCocycle` and `GroupExtension.Splitting.toCocycleOfContinuous`: the
  difference cocycle `g ↦ t g * (s g)⁻¹` of a splitting relative to the reference splitting, for a
  discrete quotient and for continuous splittings respectively.
* `GroupExtension.Splitting.ofCocycle`: the splitting `g ↦ S.inl (f g) * s g` of a cocycle `f`.
* `GroupExtension.ContinuousConjClasses`: the kernel-conjugacy classes of continuous splittings.
* `GroupExtension.Splitting.nonabelianH1Equiv` and
  `GroupExtension.Splitting.continuousNonabelianH1Equiv`: the classifications by `H¹(G, N)`.

## Main results

* `GroupExtension.Splitting.isConj_iff_exists_sectionDiff_eq`: kernel conjugacy of splittings is
  the cohomology relation of their differences with the reference splitting.
* `GroupExtension.Splitting.mk_toCocycleOfContinuous_eq_one_iff`: the class of a continuous
  splitting is the base point exactly when it is conjugate to the reference splitting.
* `GroupExtension.Splitting.map_toCocycleOfContinuous` and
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

section OfCocycle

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

end OfCocycle

section Discrete

variable [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace N]
  [MulDistribMulAction G N] (s : S.Splitting)
  (hact : ∀ g n, g • n = S.conjAct (s g) n)

/-- The cocycle measuring another splitting relative to `s`. -/
noncomputable def toCocycle (t : S.Splitting) : NonabelianH1.Cocycle G N where
  toFun := sectionDiff t.toSection s.toSection
  continuous_toFun := continuous_of_discreteTopology
  map_mul' := s.sectionDiff_mul hact t

/-- The difference cocycle is characterized by the two splittings in the middle group. -/
@[simp]
theorem inl_toCocycle (t : S.Splitting) (g : G) :
    S.inl (s.toCocycle hact t g) = t g * (s g)⁻¹ :=
  inl_sectionDiff t.toSection s.toSection g

@[simp]
theorem toCocycle_ofCocycle (f : NonabelianH1.Cocycle G N) :
    s.toCocycle hact (s.ofCocycle hact f) = f := by
  ext g
  apply S.inl_injective
  simp

@[simp]
theorem ofCocycle_toCocycle (t : S.Splitting) :
    s.ofCocycle hact (s.toCocycle hact t) = t := by
  apply DFunLike.ext
  intro g
  simp

/-- Splittings are bijective with nonabelian cocycles for the action induced by `s`. -/
noncomputable def cocycleEquiv : S.Splitting ≃ NonabelianH1.Cocycle G N where
  toFun := s.toCocycle hact
  invFun := s.ofCocycle hact
  left_inv := s.ofCocycle_toCocycle hact
  right_inv := s.toCocycle_ofCocycle hact

@[simp]
theorem cocycleEquiv_apply (t : S.Splitting) :
    s.cocycleEquiv hact t = s.toCocycle hact t := (rfl)

@[simp]
theorem cocycleEquiv_symm_apply (f : NonabelianH1.Cocycle G N) :
    (s.cocycleEquiv hact).symm f = s.ofCocycle hact f := (rfl)

/-- The reference splitting corresponds to the trivial cocycle. -/
@[simp]
theorem toCocycle_self : s.toCocycle hact s = 1 := by
  ext g
  apply S.inl_injective
  simp

/-- Cohomology of difference cocycles is exactly kernel conjugacy of splittings. -/
theorem toCocycle_equiv_iff (t u : S.Splitting) :
    s.toCocycle hact t ≈ s.toCocycle hact u ↔ S.IsConj t u := by
  rw [NonabelianH1.Cocycle.equiv_iff]
  exact (s.isConj_iff_exists_sectionDiff_eq hact t u).symm

/-- Kernel-conjugacy classes of splittings are classified by nonabelian `H¹` for the
specified reference splitting. This equivalence does not assert a group structure on `H¹`. -/
noncomputable def nonabelianH1Equiv : S.ConjClasses ≃ NonabelianH1 G N :=
  Equiv.ofBijective
    (Quotient.lift (fun t => NonabelianH1.mk (s.toCocycle hact t))
      (fun t u h => NonabelianH1.mk_eq_mk_iff.mpr
        (NonabelianH1.Cocycle.equiv_iff.mp ((s.toCocycle_equiv_iff hact t u).mpr h)))) (by
        constructor
        · intro x y
          refine Quotient.inductionOn₂ x y fun t u h => ?_
          apply Quotient.sound
          exact (s.toCocycle_equiv_iff hact t u).mp
            (NonabelianH1.Cocycle.equiv_iff.mpr (NonabelianH1.mk_eq_mk_iff.mp h))
        · intro x
          obtain ⟨f, rfl⟩ := NonabelianH1.mk_surjective x
          exact ⟨Quotient.mk _ (s.ofCocycle hact f), by simp⟩)

@[simp]
theorem nonabelianH1Equiv_mk (t : S.Splitting) :
    s.nonabelianH1Equiv hact (Quotient.mk _ t) = NonabelianH1.mk (s.toCocycle hact t) := (rfl)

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

variable [IsTopologicalGroup E] (hinl : Topology.IsInducing S.inl) {s} (hs : Continuous s)

/-- The continuous cocycle measuring a continuous splitting `t` relative to the continuous
reference splitting `s`: its value at `g` is the element of `N` that `S.inl` sends to
`t g * (s g)⁻¹` (`GroupExtension.Splitting.inl_toCocycleOfContinuous`). -/
noncomputable def toCocycleOfContinuous (t : S.Splitting) (ht : Continuous t) :
    NonabelianH1.Cocycle G N where
  toFun := sectionDiff t.toSection s.toSection
  continuous_toFun := hinl.continuous_iff.2 <|
    (ht.mul hs.inv).congr fun g ↦ (inl_sectionDiff t.toSection s.toSection g).symm
  map_mul' := s.sectionDiff_mul hact t

/-- The difference cocycle is characterized by the two splittings in the middle group. -/
@[simp]
theorem inl_toCocycleOfContinuous (t : S.Splitting) (ht : Continuous t) (g : G) :
    S.inl (s.toCocycleOfContinuous hact hinl hs t ht g) = t g * (s g)⁻¹ :=
  inl_sectionDiff t.toSection s.toSection g

/-- The reference splitting corresponds to the trivial cocycle. -/
@[simp]
theorem toCocycleOfContinuous_self : s.toCocycleOfContinuous hact hinl hs s hs = 1 := by
  ext g
  apply S.inl_injective
  simp

@[simp]
theorem toCocycleOfContinuous_ofCocycle (f : NonabelianH1.Cocycle G N) :
    s.toCocycleOfContinuous hact hinl hs (s.ofCocycle hact f)
      (s.continuous_ofCocycle hact hinl.continuous hs f) = f := by
  ext g
  apply S.inl_injective
  simp

@[simp]
theorem ofCocycle_toCocycleOfContinuous (t : S.Splitting) (ht : Continuous t) :
    s.ofCocycle hact (s.toCocycleOfContinuous hact hinl hs t ht) = t :=
  DFunLike.ext _ _ fun g ↦ by simp

/-- Continuous splittings are bijective with the continuous cocycles for the action of `G` on `N`
through the continuous reference splitting `s`: a cocycle `f` corresponds to the splitting
`g ↦ S.inl (f g) * s g`. -/
noncomputable def continuousCocycleEquiv :
    {t : S.Splitting // Continuous t} ≃ NonabelianH1.Cocycle G N where
  toFun t := s.toCocycleOfContinuous hact hinl hs t t.property
  invFun f := ⟨s.ofCocycle hact f, s.continuous_ofCocycle hact hinl.continuous hs f⟩
  left_inv t := Subtype.ext (s.ofCocycle_toCocycleOfContinuous hact hinl hs t t.property)
  right_inv := s.toCocycleOfContinuous_ofCocycle hact hinl hs

@[simp]
theorem continuousCocycleEquiv_apply (t : {t : S.Splitting // Continuous t}) :
    s.continuousCocycleEquiv hact hinl hs t = s.toCocycleOfContinuous hact hinl hs t t.property :=
  (rfl)

@[simp]
theorem coe_continuousCocycleEquiv_symm_apply (f : NonabelianH1.Cocycle G N) :
    ((s.continuousCocycleEquiv hact hinl hs).symm f : S.Splitting) = s.ofCocycle hact f :=
  (rfl)

/-- Cohomology of difference cocycles is exactly kernel conjugacy of continuous splittings. -/
theorem toCocycleOfContinuous_equiv_iff (t u : S.Splitting) (ht : Continuous t)
    (hu : Continuous u) :
    s.toCocycleOfContinuous hact hinl hs t ht ≈ s.toCocycleOfContinuous hact hinl hs u hu ↔
      S.IsConj t u := by
  rw [NonabelianH1.Cocycle.equiv_iff]
  exact (s.isConj_iff_exists_sectionDiff_eq hact t u).symm

/-- The class of the difference cocycle of `t` is the base point exactly when `t` is
`N`-conjugate to the reference splitting `s`. -/
theorem mk_toCocycleOfContinuous_eq_one_iff (t : S.Splitting) (ht : Continuous t) :
    NonabelianH1.mk (s.toCocycleOfContinuous hact hinl hs t ht) = 1 ↔ S.IsConj t s := by
  rw [← NonabelianH1.mk_one, ← s.toCocycleOfContinuous_self hact hinl hs, NonabelianH1.mk_eq_mk_iff]
  exact (s.isConj_iff_exists_sectionDiff_eq hact t s).symm

/-- **Continuous splittings up to kernel conjugacy are classified by continuous nonabelian
`H¹`** of `G` with coefficients in `N`, acted on through the continuous reference splitting `s`.
The class of a continuous splitting `t` goes to the class of its difference cocycle
`g ↦ t g * (s g)⁻¹`, and the class of `s` to the base point. -/
noncomputable def continuousNonabelianH1Equiv : S.ContinuousConjClasses ≃ NonabelianH1 G N where
  toFun := Quotient.lift (fun t ↦ NonabelianH1.mk (s.continuousCocycleEquiv hact hinl hs t))
    fun t u h ↦ NonabelianH1.mk_eq_mk_iff.2 ((s.isConj_iff_exists_sectionDiff_eq hact _ _).1 h)
  invFun := NonabelianH1.lift (fun f ↦ ContinuousConjClasses.mk (s.ofCocycle hact f)
      (s.continuous_ofCocycle hact hinl.continuous hs f)) fun f f' h ↦
    ContinuousConjClasses.mk_eq_mk_iff.2 <| (s.toCocycleOfContinuous_equiv_iff hact hinl hs _ _
      (s.continuous_ofCocycle hact hinl.continuous hs f)
      (s.continuous_ofCocycle hact hinl.continuous hs f')).1 (by simpa using h)
  left_inv x := by
    induction x using ContinuousConjClasses.induction_on with
    | mk t ht =>
      rw [ContinuousConjClasses.mk, Quotient.lift_mk, NonabelianH1.lift_mk]
      exact congrArg (Quotient.mk _)
        (Subtype.ext (s.ofCocycle_toCocycleOfContinuous hact hinl hs t ht))
  right_inv x := by
    induction x using NonabelianH1.induction_on with
    | mk f =>
      rw [NonabelianH1.lift_mk, ContinuousConjClasses.mk, Quotient.lift_mk]
      simp

@[simp]
theorem continuousNonabelianH1Equiv_mk (t : S.Splitting) (ht : Continuous t) :
    s.continuousNonabelianH1Equiv hact hinl hs (ContinuousConjClasses.mk t ht) =
      NonabelianH1.mk (s.toCocycleOfContinuous hact hinl hs t ht) :=
  (rfl)

/-- The inverse classification recovers the splitting associated to a representing cocycle. -/
@[simp]
theorem continuousNonabelianH1Equiv_symm_mk (f : NonabelianH1.Cocycle G N) :
    (s.continuousNonabelianH1Equiv hact hinl hs).symm (NonabelianH1.mk f) =
      ContinuousConjClasses.mk (s.ofCocycle hact f)
        (s.continuous_ofCocycle hact hinl.continuous hs f) := by
  rw [Equiv.symm_apply_eq, continuousNonabelianH1Equiv_mk, toCocycleOfContinuous_ofCocycle]

/-- The class of the reference splitting goes to the base point. -/
theorem continuousNonabelianH1Equiv_mk_self :
    s.continuousNonabelianH1Equiv hact hinl hs (ContinuousConjClasses.mk s hs) = 1 := by
  rw [continuousNonabelianH1Equiv_mk, toCocycleOfContinuous_self, NonabelianH1.mk_one]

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

variable [IsTopologicalGroup E'] (hinl' : Topology.IsInducing S'.inl) (hs' : Continuous s')

/-- **Naturality of the difference cocycle**: if a homomorphism `φ` of extensions over the
identity of `G`, restricting to `φN` on the kernels, carries `s` to `s'` and `t` to `t'`, then
`φN` carries the difference cocycle of `t` relative to `s` to that of `t'` relative to `s'`. -/
theorem map_toCocycleOfContinuous (φN : N →ₜ* N') (hφ : ∀ n, φ (S.inl n) = S'.inl (φN n))
    {t : S.Splitting} {t' : S'.Splitting} (ht : Continuous t) (ht' : Continuous t')
    (htt' : ∀ g, t' g = φ (t g)) :
    (s.toCocycleOfContinuous hact hinl hs t ht).map (ContinuousMonoidHom.id G) φN
        (s.compatible_of_map_inl hact hact' hss' φN hφ) =
      s'.toCocycleOfContinuous hact' hinl' hs' t' ht' := by
  ext g
  apply S'.inl_injective
  rw [NonabelianH1.Cocycle.map_apply, ← hφ]
  simp [htt', hss']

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
    s.map_toCocycleOfContinuous hact hinl hs hact' hss' hinl' hs' φN hφ ht ht' htt']

end Map

end Continuous

end GroupExtension.Splitting
