/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.SmoothOrbit
public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.Countable
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace

/-!
# Rational representatives of finite Heisenberg translates

For compactly supported locally constant vectors in the finite-adelic reproducing model,
two finite-adelic translation parameters can be replaced simultaneously by rational vectors
that preserve both translates exactly. The rational pair can be chosen in any prescribed
neighbourhood of the original pair. In particular, when the second parameter is an adelic
multiple of the first, the rational replacements can satisfy any open congruence condition
around that relation.

This is the rational approximation step of `New.Parameters.exists_rational_translate_eq` in
[lsernau/grh-lean, `New/Derivatives/Vacuum/IntegralVacuum.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean
-/

public section

open Filter IsDedekindDomain Matrix MeasureTheory NumberField Topology
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The finite-adelic Heisenberg bicharacter is jointly locally constant. -/
theorem isLocallyConstant_finiteHeisenbergDatum (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) :
    IsLocallyConstant fun p : (ι → 𝔸ᶠ[E]) × (ι → 𝔸ᶠ[E]) ↦
      finiteHeisenbergDatum ι t ht p.1 p.2 := by
  simp only [finiteHeisenbergDatum_apply]
  have h : Continuous (fun p : (ι → 𝔸ᶠ[E]) × (ι → 𝔸ᶠ[E]) ↦ t * (star p.2 ⬝ᵥ p.1)) :=
    continuous_const.mul (continuous_snd.star.dotProduct continuous_fst)
  exact ((GlobalNumberFields.isLocallyConstant_finiteAdeleAddChar (K := E)).comp_continuous h).comp
    ((↑) : Circle → ℂ)

namespace ReproducingModel

/-- Replace two finite-adelic translation parameters by rational vectors, preserving both
translated vectors exactly and satisfying any prescribed neighbourhood condition on the pair.
The vectors being translated may belong to different finite reproducing models. -/
theorem exists_rational_heisenbergRep_eq {t t' : 𝔸ᶠ[E]} {ht : t ∈ skewAdjoint 𝔸ᶠ[E]}
    {ht' : t' ∈ skewAdjoint 𝔸ᶠ[E]} {μ μ' : Measure (ι → 𝔸ᶠ[E])}
    [μ.IsAddLeftInvariant] [μ'.IsAddLeftInvariant] {e e' : (ι → 𝔸ᶠ[E]) → ℂ}
    [(finiteHeisenbergDatum ι t ht).IsVacuum μ e]
    [(finiteHeisenbergDatum ι t' ht').IsVacuum μ' e']
    (v : ReproducingModel (finiteHeisenbergDatum ι t ht) μ e)
    (v' : ReproducingModel (finiteHeisenbergDatum ι t' ht') μ' e')
    (hv : IsLocallyConstant (v : (ι → 𝔸ᶠ[E]) → ℂ)) (hc : HasCompactSupport (v : (ι → 𝔸ᶠ[E]) → ℂ))
    (hv' : IsLocallyConstant (v' : (ι → 𝔸ᶠ[E]) → ℂ))
    (hc' : HasCompactSupport (v' : (ι → 𝔸ᶠ[E]) → ℂ))
    {x y : ι → 𝔸ᶠ[E]} {U : Set ((ι → 𝔸ᶠ[E]) × (ι → 𝔸ᶠ[E]))} (hU : U ∈ 𝓝 (x, y)) :
    ∃ a b : ι → E,
      ((fun i ↦ algebraMap E 𝔸ᶠ[E] (a i)), (fun i ↦ algebraMap E 𝔸ᶠ[E] (b i))) ∈ U ∧
      heisenbergRep (fun i ↦ algebraMap E 𝔸ᶠ[E] (a i)) v = heisenbergRep x v ∧
      heisenbergRep (fun i ↦ algebraMap E 𝔸ᶠ[E] (b i)) v' = heisenbergRep y v' := by
  have h₁ := v.isLocallyConstant_heisenbergRep hv hc (isLocallyConstant_finiteHeisenbergDatum t ht)
  have h₂ := v'.isLocallyConstant_heisenbergRep hv' hc'
    (isLocallyConstant_finiteHeisenbergDatum t' ht')
  let F (z : (ι → 𝔸ᶠ[E]) × (ι → 𝔸ᶠ[E])) := (heisenbergRep z.1 v, heisenbergRep z.2 v')
  have hF : IsLocallyConstant F :=
    (h₁.comp_continuous continuous_fst).prodMk (h₂.comp_continuous continuous_snd)
  have hd : DenseRange (fun (a : ι → E) i ↦ algebraMap E 𝔸ᶠ[E] (a i)) :=
    DenseRange.piMap fun _ ↦ FiniteAdeleRing.denseRange_algebraMap (𝓞 E) E
  obtain ⟨V, hVU, hV, hxy⟩ := mem_nhds_iff.mp hU
  obtain ⟨⟨a, b⟩, hab, heq⟩ := (hd.prodMap hd).exists_mem_open
    (hV.inter (hF.isOpen_fiber (F (x, y)))) ⟨(x, y), hxy, rfl⟩
  exact ⟨a, b, hVU hab, Prod.mk.inj heq⟩

end ReproducingModel
end TauCeti
