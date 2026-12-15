/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv

/-!
# Locality of mixed coordinate derivatives

Two functions that agree near a position-frequency pair have the same mixed coordinate derivatives
there (`Filter.EventuallyEq.mixedDeriv_eq`). In particular, an indicator preserves mixed
derivatives in the interior of its set. Multiplication by a position or frequency cutoff makes
every mixed derivative vanish outside the cutoff's topological support. These statements hold
without smoothness assumptions on the functions or cutoffs.
-/

public section

namespace TauCeti

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {a b : CoordinateSpace n × CoordinateSpace n → A}

/-- Mixed derivatives at `(x, ξ)` only depend on the germ of the function at `(x, ξ)`. -/
theorem _root_.Filter.EventuallyEq.mixedDeriv_eq {x ξ : CoordinateSpace n}
    (h : a =ᶠ[nhds (x, ξ)] b) (α β : List (Fin n)) :
    mixedDeriv α β a x ξ = mixedDeriv α β b x ξ := by
  rw [nhds_prod_eq] at h
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 h
  have h' : (fun y => coordinateDeriv β (fun η => a (y, η)) ξ) =ᶠ[nhds x]
      fun y => coordinateDeriv β (fun η => b (y, η)) ξ := by
    filter_upwards [hpa] with y hy
    have hy' : (fun η => a (y, η)) =ᶠ[nhds ξ] fun η => b (y, η) := by
      filter_upwards [hpb] with η hη using hab hy hη
    exact (hy'.coordinateDeriv β).eq_of_nhds
  rw [mixedDeriv_def, mixedDeriv_def, (h'.coordinateDeriv α).eq_of_nhds]

/-- Mixed derivatives at `x` only depend on the values at positions near `x`: if `a` and `b` agree
for all frequencies at all positions near `x`, then so do all their mixed derivatives at `x`. -/
theorem mixedDeriv_congr_of_eventually {x : CoordinateSpace n}
    (h : ∀ᶠ y in nhds x, ∀ η, a (y, η) = b (y, η)) (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = mixedDeriv α β b x ξ := by
  apply Filter.EventuallyEq.mixedDeriv_eq _ α β
  exact (continuous_fst.continuousAt.eventually h).mono fun p hp => hp p.2

/-- If `a` vanishes for all frequencies at all positions near `x`, then so do all its mixed
derivatives at `x`. -/
theorem mixedDeriv_eq_zero_of_eventually {x : CoordinateSpace n}
    (h : ∀ᶠ y in nhds x, ∀ η, a (y, η) = 0) (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = 0 :=
  (mixedDeriv_congr_of_eventually (b := 0) h α β ξ).trans (mixedDeriv_zero α β x ξ)

/-- Restricting a function by an indicator preserves its mixed derivatives at every point
where the set is a neighborhood. -/
theorem mixedDeriv_indicator_of_mem_nhds {U : Set (CoordinateSpace n × CoordinateSpace n)}
    {x ξ : CoordinateSpace n} (hU : U ∈ nhds (x, ξ)) (α β : List (Fin n)) :
    mixedDeriv α β (U.indicator a) x ξ = mixedDeriv α β a x ξ :=
  Filter.EventuallyEq.mixedDeriv_eq
    (Filter.eventually_of_mem hU fun _ hp => Set.indicator_of_mem hp a) α β

variable {R : Type*} [Zero R] [SMulWithZero R A]

/-- Away from the support of a position cutoff `ψ`, every mixed derivative of `ψ(x) a(x, ξ)`
vanishes. -/
theorem mixedDeriv_comp_fst_smul_eq_zero_of_notMem_tsupport {ψ : CoordinateSpace n → R}
    {x : CoordinateSpace n} (hx : x ∉ tsupport ψ) (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p => ψ p.1 • a p) x ξ = 0 := by
  refine mixedDeriv_eq_zero_of_eventually ?_ α β ξ
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy η
  simp [hy]

/-- Outside the support of a frequency cutoff, all mixed derivatives of its product with
`a` vanish. -/
theorem mixedDeriv_comp_snd_smul_eq_zero_of_notMem_tsupport {ψ : CoordinateSpace n → R}
    (α β : List (Fin n)) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ∉ tsupport ψ) :
    mixedDeriv α β (fun p => ψ p.2 • a p) x ξ = 0 := by
  refine (Filter.EventuallyEq.mixedDeriv_eq (b := 0) ?_ α β).trans (mixedDeriv_zero α β x ξ)
  filter_upwards [continuous_snd.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hξ)]
    with p hp
  simp [hp]

end TauCeti
