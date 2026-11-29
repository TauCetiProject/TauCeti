/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ValuationCriterion

/-!
# Supports and principal unitary levels

An integral adelic unitary matrix lies in a principal congruence level if its components
satisfy the imposed local congruences. In particular, an integral matrix supported away
from the prime divisors of the level ideal belongs to the level. This ensures that local
spherical vectors can be obtained from vectors fixed by a level imposing congruences
only at other places.

The supported-subgroup inclusion is the principal-congruence step of
`New.Data.IsMarked.maxCompactAt_le_levelX` in
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- Membership in the principal unitary level is integrality together with entrywise
congruence to the identity at each positive prime power dividing the level ideal. -/
theorem mem_principalUnitaryLevel_iff_forall_valued_le {N : Ideal (𝓞 E)}
    {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ principalUnitaryLevel E ι N ↔ g ∈ integralAdelicUnitaryGroup E ι ∧
      ∀ (w : HeightOneSpectrum (𝓞 E)) (k : ℕ), 0 < k → N ≤ w.asIdeal ^ k → ∀ i j : ι,
        Valued.v ((proj E ι w g : Matrix ι ι (w.adicCompletion E)) i j -
          (1 : Matrix ι ι (w.adicCompletion E)) i j) ≤ WithZero.exp (-(k : ℤ)) := by
  have hlocal (h : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E))
      (hh : FiniteAdeleRing.integralGL E ι h = g) (w : HeightOneSpectrum (𝓞 E)) (i j : ι) :
      ((↑((h : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j -
        (1 : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j) : 𝔸ᶠ[E]) w) =
        (proj E ι w g : Matrix ι ι (w.adicCompletion E)) i j -
          (1 : Matrix ι ι (w.adicCompletion E)) i j := by
    simp only [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, proj_apply, ← hh,
      FiniteAdeleRing.integralGL_apply, Matrix.one_apply]
    split <;> simp
  constructor
  · intro hg
    obtain ⟨h, hh, hN⟩ := mem_principalUnitaryLevel_iff.mp hg
    refine ⟨principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N hg, fun w k hk hle i j ↦ ?_⟩
    rw [← hlocal h hh w i j]
    exact FiniteAdeleRing.mem_completedIdeal_iff_forall_valued_le.mp (hN i j) w k hk hle
  · rintro ⟨hg, hN⟩
    obtain ⟨h, hh⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.mp hg
    refine mem_principalUnitaryLevel_iff.mpr ⟨h, hh, fun i j ↦ ?_⟩
    refine FiniteAdeleRing.mem_completedIdeal_iff_forall_valued_le.mpr fun w k hk hle ↦ ?_
    rw [hlocal h hh w i j]
    exact hN w k hk hle i j

/-- An integral subgroup supported on `S` is contained in the principal level of `N` if no
place in `S` divides `N`. No squarefreeness or splitness is required. -/
theorem inf_supportedOn_le_principalUnitaryLevel {S : Set (HeightOneSpectrum (𝓞 E))}
    {N : Ideal (𝓞 E)} (hS : ∀ w ∈ S, ¬ N ≤ w.asIdeal) :
    integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι S ≤ principalUnitaryLevel E ι N := by
  rintro g ⟨hg, hgs⟩
  refine mem_principalUnitaryLevel_iff_forall_valued_le.mpr ⟨hg, fun w k hk hle i j ↦ ?_⟩
  have hw : w ∉ S := fun hw ↦ hS w hw (hle.trans (Ideal.pow_le_self hk.ne'))
  simp [mem_supportedOn_iff.mp hgs w hw]

end TauCeti.finiteAdelicUnitaryGroup
