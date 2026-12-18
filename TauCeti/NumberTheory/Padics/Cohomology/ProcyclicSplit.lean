/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.NumberTheory.Padics.Cohomology
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# First continuous cohomology through a split coefficient projection

For a topologically cyclic group with generator `g`, a continuous split equivariant
coefficient projection induces an isomorphism on first cohomology if `g - 1` is surjective
on its kernel. A projected coboundary lifts along the section, leaving a cocycle whose
generator value lies in the kernel of the projection. The kernel-surjectivity hypothesis
makes this remaining generator value a coboundary. Density of the powers of `g` gives
equality of the continuous cocycles.

In the case of the additive p-adic integers and trivial coefficients on the retained
summand, first cohomology is that summand by evaluating the projected cocycle at one.
This is the split-coefficient calculation used with normalized trace projections in
the cyclotomic Banach cohomology calculation.
-/

public section

namespace TauCeti.ContCohomology

section Split

variable {G M N : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction G M] [ContinuousSMul G M]
  [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction G N] [ContinuousSMul G N]

/-- A split coefficient projection induces an isomorphism on first continuous cohomology
when the generator minus the identity maps onto the kernel of the projection. -/
noncomputable def H1.equivOfSplitProjectionOfDenseZpowers {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G))
    (f : M →+[G] N) (s : N →+[G] M) (hf : Continuous f) (hs : Continuous s)
    (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, g • m - m = x) : H1 G M ≃+ H1 G N :=
  AddEquiv.ofBijective (explicitCoeff1 G M f hf) ⟨by
    rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | _ c =>
      rw [AddMonoidHom.mem_ker, explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
      obtain ⟨n, hn⟩ := hx
      have hfn : g • n - n = f (c.val g) :=
        (hn g).trans (cocyclesMap1_apply G M G N (ContinuousMonoidHom.id G) f hf
          (fun a x ↦ f.map_smul a x) c g)
      have hfsmul : f (g • s n) = g • f (s n) := f.map_smul g (s n)
      let z := c.val g - (g • s n - s n)
      have hz : f z = 0 := by
        dsimp only [z]
        rw [map_sub, map_sub, hfsmul, hfs, ← hfn, sub_self]
      obtain ⟨m, hm⟩ := hker z hz
      have hvalue : g • (s n + m) - (s n + m) = c.val g := by
        calc
          _ = (g • s n - s n) + (g • m - m) := by rw [smul_add]; abel
          _ = _ := by rw [hm]; dsimp only [z]; abel
      rw [H1pi_eq_zero_iff, mem_B1_iff]
      have heq : d0 G M (s n + m) = c.val :=
        eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top (s := {g})
          (B1_le_Z1 G M (d0_mem_B1 (s n + m))) c.property
          (by rwa [← Subgroup.zpowers_eq_closure, ← Subgroup.dense_iff_topologicalClosure_eq_top])
          (fun a ha ↦ (Set.mem_singleton_iff.mp ha).symm ▸ (d0_apply _ g).trans hvalue)
      exact ⟨s n + m, fun a ↦ (d0_apply _ a).symm.trans (congrFun heq a)⟩, by
    intro x
    refine ⟨explicitCoeff1 G N s hs x, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
    have he : f.comp s = DistribMulActionHom.id G := by ext n; exact hfs n
    have hh (q : N →+[G] N) (hq : Continuous q) (h : q = DistribMulActionHom.id G) :
        explicitCoeff1 G N q hq = AddMonoidHom.id _ := by
      subst q
      exact explicitCoeff1_id G N
    have hc := hh (f.comp s) (hf.comp hs) he
    rw [hc]
    rfl⟩

/-- This equivalence acts by the coefficient projection. -/
theorem H1.equivOfSplitProjectionOfDenseZpowers_apply {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G))
    (f : M →+[G] N) (s : N →+[G] M) (hf : Continuous f) (hs : Continuous s)
    (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, g • m - m = x) (c : H1 G M) :
    H1.equivOfSplitProjectionOfDenseZpowers hg f s hf hs hfs hker c =
      explicitCoeff1 G M f hf c := by
  rfl

end Split

section PadicInt

variable {p : ℕ} [Fact p.Prime] {M N : Type*}
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction (Multiplicative ℤ_[p]) M] [ContinuousSMul (Multiplicative ℤ_[p]) M]
  [AddCommGroup N] [Module ℤ_[p] N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [T2Space N] [ContinuousSMul ℤ_[p] N]
  [DistribMulAction (Multiplicative ℤ_[p]) N] [ContinuousSMul (Multiplicative ℤ_[p]) N]

local notation "gen" => Multiplicative.ofAdd (1 : ℤ_[p])

/-- For a `ℤ_p`-action with a split projection onto trivial coefficients, the first
cohomology is the retained coefficient module when the generator minus the identity is
surjective on the kernel of the projection. -/
noncomputable def H1.padicIntEquivOfSplitProjection
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n) :
    H1 (Multiplicative ℤ_[p]) M ≃+ N :=
  (H1.equivOfSplitProjectionOfDenseZpowers (g := gen)
    (by rw [Subgroup.zpowers_eq_closure, Subgroup.dense_iff_topologicalClosure_eq_top,
      TauCeti.topologicallyGenerates_ofAdd_one_padicInt])
    f s hf hs hfs hker).trans (TauCeti.padicIntH1Equiv htriv)

/-- The isomorphism evaluates the projected cocycle at the additive generator one. -/
theorem H1.padicIntEquivOfSplitProjection_apply_mk
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n)
    (c : Z1 (Multiplicative ℤ_[p]) M) :
    H1.padicIntEquivOfSplitProjection f s hf hs hfs hker htriv
      (c : H1 (Multiplicative ℤ_[p]) M) = f (c.val gen) := by
  rw [H1.padicIntEquivOfSplitProjection, AddEquiv.trans_apply,
    H1.equivOfSplitProjectionOfDenseZpowers_apply, explicitCoeff1_mk,
    TauCeti.padicIntH1Equiv_apply_mk]
  exact cocyclesMap1_apply _ _ _ _ _ _ _ _ c gen

section Linear

variable {R : Type*} [Semiring R] [Module R M] [Module R N]
  [SMulCommClass (Multiplicative ℤ_[p]) R M] [ContinuousConstSMul R M]

/-- The split-coefficient cohomology isomorphism is linear over any ring of continuous
scalars commuting with the action when the coefficient projection is linear. -/
noncomputable def H1.padicIntLinearEquivOfSplitProjection
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n)
    (hlin : ∀ (r : R) (m : M), f (r • m) = r • f m) :
    H1 (Multiplicative ℤ_[p]) M ≃ₗ[R] N where
  toAddEquiv := H1.padicIntEquivOfSplitProjection f s hf hs hfs hker htriv
  map_smul' r c := by
    induction c using QuotientAddGroup.induction_on with
    | _ z =>
      change H1.padicIntEquivOfSplitProjection f s hf hs hfs hker htriv
          (r • (z : H1 (Multiplicative ℤ_[p]) M)) =
        r • H1.padicIntEquivOfSplitProjection f s hf hs hfs hker htriv
          (z : H1 (Multiplicative ℤ_[p]) M)
      rw [H1.smul_mk, H1.padicIntEquivOfSplitProjection_apply_mk,
        H1.padicIntEquivOfSplitProjection_apply_mk]
      exact hlin r (z.val gen)

end Linear

end PadicInt

end TauCeti.ContCohomology
