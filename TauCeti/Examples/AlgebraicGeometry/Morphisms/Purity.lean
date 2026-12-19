/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.FieldTheory.RatFunc.PowerTower
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic

/-!
# Purity in dimension zero

For a field of characteristic `p > 0`, the inclusion `K(uᵖ) ⊂ K(u)` induces a finite dominant
map of regular integral schemes. Both spectra have dimension zero, so the codimension-one
test for étaleness misses the ramification at their unique point. This explains the positive
dimension bound in local purity and the generic étaleness assumption in the global criterion.
The field-theoretic inputs are `TauCeti.RatFunc.finrank_adjoin_X_pow` and
`TauCeti.RatFunc.isPurelyInseparable_adjoin_X_pow`.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

/-- The finite dominant map from the spectrum of `K(u)` to that of `K(uᵖ)` in characteristic
`p` is ramified everywhere, although neither scheme has any codimension-one points.
Taking `K = 𝔽_p` and `t = uᵖ` gives the extension `𝔽_p(t^{1/p}) / 𝔽_p(t)`. -/
theorem test_purity_purely_inseparable_adjoin_X_pow (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    let E := IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ p}
    let f := Spec.algebraMap E (RatFunc K)
    IsFinite f ∧ IsDominant f ∧
      IsRegular (Spec (.of E)) ∧ IsRegular (Spec (.of (RatFunc K))) ∧
      (∀ x : Spec (.of (RatFunc K)), ringKrullDim ((Spec (.of (RatFunc K))).presheaf.stalk x) = 0) ∧
      (∀ x : Spec (.of E), ringKrullDim ((Spec (.of E)).presheaf.stalk x) = 0) ∧
      f.ramificationLocus = Set.univ ∧ ¬ Etale f := by
  intro E f
  have hp := Fact.out (p := p.Prime)
  have hdeg : Module.finrank E (RatFunc K) = p := RatFunc.finrank_adjoin_X_pow K p
  have : Module.Finite E (RatFunc K) := Module.finite_of_finrank_pos (hdeg.symm ▸ hp.pos)
  have hfin : IsFinite f :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hdom : IsDominant f :=
    ⟨(Function.surjective_to_subsingleton f).denseRange⟩
  have hdim (X : Scheme) [Subsingleton X] (x : X) :
      ringKrullDim (X.presheaf.stalk x) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr
      (fun y _ ↦ le_of_eq (Subsingleton.elim y x))]
    simp
  have hne : ¬ Etale f := by
    intro he
    have := ((Spec.locallyOfFiniteType_and_formallyUnramified_algebraMap_iff E (RatFunc K)).mp
      ⟨inferInstance, inferInstance⟩).2
    have hsurj := IsPurelyInseparable.surjective_algebraMap_of_isSeparable E (RatFunc K)
    exact hp.ne_one (hdeg.symm.trans (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap E (RatFunc K)).injective, hsurj⟩))
  refine ⟨hfin, hdom, inferInstance, inferInstance, hdim _, hdim _, ?_, hne⟩
  rw [f.ramificationLocus_eq_nonEtaleLocus]
  exact Set.Nonempty.eq_univ (Set.ne_empty_iff_nonempty.mp (mt f.nonEtaleLocus_eq_empty_iff.mp hne))

end TauCeti.AlgebraicGeometry
