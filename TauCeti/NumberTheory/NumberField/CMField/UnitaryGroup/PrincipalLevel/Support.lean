/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Support

/-!
# Elements of the principal level supported away from the level

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group,
`K₀ = G_f ∩ GL_n(Ô)` and `K(𝔑) = {g ∈ K₀ : g ≡ 1 mod 𝔑Ô}` the principal level of an ideal `𝔑` of
`𝓞 E` (`TauCeti.principalUnitaryLevel`). An element of `K₀` whose components are `1` away from a
finite set `S` of places, none of which contains `𝔑`, lies in `K(𝔑)`: the entries of `g - 1` are
integral adeles vanishing off `S`, so they lie in `𝔑Ô`
(`IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_of_forall_notMem_eq_zero`).

## Main results

* `TauCeti.inf_supportedOn_le_principalUnitaryLevel`: `K₀ ∩ supportedOn S ≤ K(𝔑)` when no place
  of `S` contains `𝔑`.

## Attribution

Adapted from the proof of `New.Variety.SafePlace.mem_levelSpace_conjAtSplit` in
`src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean). There the
place-by-place description of the level is proved through valuations of the entries; here it goes
through the subgroup `supportedOn` and the completed ideal.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Elements supported away from `𝔑` lie in the principal level.** An element of `K₀` whose
components are `1` away from a finite set `S` of places, none of which contains `𝔑`, lies in the
principal level `K(𝔑)` of `G_f`. -/
theorem inf_supportedOn_le_principalUnitaryLevel {𝔑 : Ideal (𝓞 E)}
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ v ∈ S, ¬ 𝔑 ≤ v.asIdeal) :
    integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι S ≤ principalUnitaryLevel E ι 𝔑 := by
  rintro g ⟨hK, hS'⟩
  obtain ⟨h, hh⟩ := (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hK)
  refine mem_principalUnitaryLevel_iff.2 ⟨h, hh, fun i j ↦ ?_⟩
  refine mem_completedIdeal_of_forall_notMem_eq_zero hS fun v hv ↦ ?_
  -- the component of `g` at `v ∉ S` is `1`
  have hv1 : ((h i j : 𝔸ᶠ[E]) v) = (1 : Matrix ι ι (v.adicCompletion E)) i j := by
    have h1 := congrArg
      (fun M : GL ι (v.adicCompletion E) ↦ (M : Matrix ι ι (v.adicCompletion E)) i j)
      ((mem_supportedOn_iff.1 hS') v (by simpa using hv))
    simpa [← hh, FiniteAdeleRing.integralGL_apply] using h1
  rw [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, hv1]
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

end TauCeti
