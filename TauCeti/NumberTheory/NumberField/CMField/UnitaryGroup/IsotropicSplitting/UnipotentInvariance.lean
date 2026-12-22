/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.CutLevi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation

/-!
# Invariance under adelic unipotent radicals from right invariance at a set of places

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames
(`TauCeti.FramedHermitianSpace`), `D` a rational isotropic splitting of `V` over `V₀`, and `S` a
nonempty set of finite places stable under conjugation. Let `f` be a continuous function on the
adelic unitary group `G(V)`, left invariant under the rational points `Γ_V` and right invariant
under the finite points `G_f^S` supported on `S`. Then `f` is also left invariant under `G_f^S`
(`TauCeti.adelicUnitaryGroup.apply_ofFinite_mul_eq`).

The parameters `(x₀⁻¹ ξ + u, β + a)` of the adelic unipotent elements `n(c, b)` of `D`, with `ξ`
and `β` rational and `u` and `a` supported on `S`, are dense (additive strong approximation,
`NumberField.AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported`). Such an element is a
rational unipotent element times an adelic unipotent element with parameters supported on `S`, which
is itself supported on `S` because `S` is stable under conjugation; so it fixes `f`, and by
continuity every adelic unipotent element of `D` fixes `f`
(`TauCeti.IsotropicSplitting.apply_adelicUnipotent_mul_eq`).

Applied to `D` and `D.swap` along one hyperbolic plane, this gives the hypotheses of
`TauCeti.IsotropicSplitting.exists_forall_apply_cut_rationalEmbedding_levi_mul_eq`.

## Main results

* `TauCeti.IsotropicSplitting.apply_adelicUnipotent_mul_eq_of_forall_indicatorOne_smul`: let `f` be
  continuous with values in a `T1` space and left invariant under the rational unipotent elements of
  `D`. If left translation by the adelic unipotent elements of `D` with parameters supported on `S`,
  for a nonempty set `S` of finite places, does not change `f` at one point `g`, then no adelic
  unipotent element of `D` changes `f` at `g`.
* `TauCeti.IsotropicSplitting.apply_adelicUnipotent_mul_eq`: left translation by every adelic
  unipotent element of `D` fixes `f`.
* `TauCeti.IsotropicSplitting.exists_forall_apply_cut_rationalEmbedding_levi_mul_eq_of_supportedOn`:
  rational Levi lifts whose cuts fix `f`.

## Attribution

Adapted from the steps `h_agree` and `h_rad` of the proof of
`New.Exchange.IsAutFunction.apply_eq_apply_one` in
`grh/src/Lib/SiegelWeil/Formula/StrongApproximation.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the invariance is assumed under the radicals of
all splittings; here it is proved for one splitting `D` at a time.
The statement at one point is the density argument of
`New.Space.Splitting.borderedCentreCoeff_radicalElement_mul` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {j : Eˣ} (hj : star (j : E) = -j)

/-- The algebraic step of the density argument. An adelic unipotent element whose parameters are
rational up to a correction supported on `S` is a rational unipotent element times one with
parameters supported on `S`, so it does not change the value of `f` at `g`. -/
private theorem apply_adelicUnipotent_add_mul_eq
    (D : IsotropicSplitting V.gram V₀.gram p) {S : Set (HeightOneSpectrum (𝓞 E))}
    {X : Type*} {f : adelicUnitaryGroup E s → X}
    (hrat : ∀ (ξ : Matrix n₀ p E) (β : Matrix p p E) (g),
      f (D.adelicUnipotent hj ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          ξ.map (algebraMap E _), (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * ξ.map (algebraMap E _))
        (β.map (algebraMap E _), β.map (algebraMap E _)) * g) = f g)
    {g : adelicUnitaryGroup E s}
    (hS : ∀ (c : Matrix n₀ p 𝔸ᶠ[E]) (b : Matrix p p 𝔸ᶠ[E]),
      f (D.adelicUnipotent hj (0, FiniteAdeleRing.indicatorOne (K := E) S • c)
        (0, FiniteAdeleRing.indicatorOne (K := E) S • b) * g) = f g)
    (ξ : Matrix n₀ p E) (β : Matrix p p E) {u : Matrix n₀ p 𝔸ᶠ[E]} {a : Matrix p p 𝔸ᶠ[E]}
    (hu : FiniteAdeleRing.indicatorOne (K := E) S • u = u)
    (ha : FiniteAdeleRing.indicatorOne (K := E) S • a = a) :
    f (D.adelicUnipotent hj ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          ξ.map (algebraMap E _),
        (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * ξ.map (algebraMap E _) + u)
      (β.map (algebraMap E _), β.map (algebraMap E _) + a) * g) = f g := by
  -- The rational part of the parameters, and the finite correction supported on `S`.
  set y := (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * ξ.map (algebraMap E _)
  set a' := a - algebraMap E 𝔸ᶠ[E] j • (yᴴ * u)
  have hsplit : D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ _)⁻¹ * ξ.map (algebraMap E _), y + u)
        (β.map (algebraMap E _), β.map (algebraMap E _) + a) =
      D.adelicUnipotent hj ((V₀.frame.1 : Matrix n₀ n₀ _)⁻¹ * ξ.map (algebraMap E _), y)
          (β.map (algebraMap E _), β.map (algebraMap E _)) *
        D.adelicUnipotent hj (0, u) (0, a') := by
    rw [adelicUnipotent_mul_adelicUnipotent]
    congr 1
    · simp
    · simp only [adelicUnipotentCocycle_def, Matrix.mul_zero, smul_zero, Prod.mk_add_mk, add_zero,
        a']
      congr 1
      abel
  have ha' : FiniteAdeleRing.indicatorOne (K := E) S • a' = a' := by
    rw [smul_sub, ha, smul_comm (FiniteAdeleRing.indicatorOne (K := E) S), ← Matrix.mul_smul, hu]
  rw [hsplit, mul_assoc, hrat, ← hu, ← ha', hS]

/-- **Invariance at a point under an adelic unipotent radical.** Let `S` be a nonempty set of
finite places with indicator `e_S`, and `f` a continuous function on `G(V)`, left invariant under
the rational unipotent elements of a rational splitting `D`. If left translation by the adelic
unipotent elements `n((0, e_S c), (0, e_S b))` does not change the value of `f` at `g`, then neither
does left translation by any adelic unipotent element of `D`. -/
theorem apply_adelicUnipotent_mul_eq_of_forall_indicatorOne_smul
    (D : IsotropicSplitting V.gram V₀.gram p) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSne : S.Nonempty)
    {X : Type*} [TopologicalSpace X] [T1Space X] {f : adelicUnitaryGroup E s → X}
    (hf : Continuous f)
    (hrat : ∀ (ξ : Matrix n₀ p E) (β : Matrix p p E) (g),
      f (D.adelicUnipotent hj ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          ξ.map (algebraMap E _), (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * ξ.map (algebraMap E _))
        (β.map (algebraMap E _), β.map (algebraMap E _)) * g) = f g)
    {g : adelicUnitaryGroup E s}
    (hS : ∀ (c : Matrix n₀ p 𝔸ᶠ[E]) (b : Matrix p p 𝔸ᶠ[E]),
      f (D.adelicUnipotent hj (0, FiniteAdeleRing.indicatorOne (K := E) S • c)
        (0, FiniteAdeleRing.indicatorOne (K := E) S • b) * g) = f g)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    f (D.adelicUnipotent hj c b * g) = f g := by
  have hd := (AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported (κ := p) hSne V₀.frame).prod
    (AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported (ι := p) (κ := p) hSne 1)
  have hcont : Continuous fun q : (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ×
      (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ↦
        f (D.adelicUnipotent hj q.1 q.2 * g) :=
    hf.comp ((D.continuous_adelicUnipotent hj).mul continuous_const)
  -- the condition on `(c, b)` is closed, since points of `X` are closed
  refine hd.induction (P := fun q ↦ f (D.adelicUnipotent hj q.1 q.2 * g) = f g) ?_
    (isClosed_singleton.preimage hcont) (c, b)
  rintro ⟨_, _⟩ ⟨⟨ξ, u, hu, rfl⟩, ⟨β, a, ha, rfl⟩⟩
  simp only [Prod.fst_one, Prod.snd_one, Units.val_one, inv_one, Matrix.one_mul]
  exact D.apply_adelicUnipotent_add_mul_eq hj hrat hS ξ β hu ha

/-- **Left invariance under an adelic unipotent radical.** Let `S` be a nonempty set of finite
places stable under conjugation, and `f` a continuous function on `G(V)`, left invariant under
`Γ_V` and right invariant under the finite points supported on `S`. Then left translation by every
adelic unipotent element `n(c, b)` of a rational splitting `D` fixes `f`. -/
theorem apply_adelicUnipotent_mul_eq (D : IsotropicSplitting V.gram V₀.gram p)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (hSne : S.Nonempty)
    {X : Type*} [TopologicalSpace X] [T1Space X] {f : adelicUnitaryGroup E s → X}
    (hf : Continuous f) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hfS : ∀ h ∈ finiteAdelicUnitaryGroup.supportedOn E n S, ∀ g,
      f (g * adelicUnitaryGroup.ofFinite E s h) = f g)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    f (D.adelicUnipotent hj c b * g) = f g := by
  refine D.apply_adelicUnipotent_mul_eq_of_forall_indicatorOne_smul hj hSne hf
    (fun ξ β ↦ hΓ _ (D.adelicUnipotent_mem_rationalPoints hj ξ β)) (fun c b ↦ ?_) c b
  -- The element is the cut of `n((0, c), (0, b))` along `S`, a finite point supported on `S`.
  rw [← D.cut_adelicUnipotent hj hS (0, c) (0, b), adelicUnitaryGroup.cut_apply]
  exact adelicUnitaryGroup.apply_ofFinite_mul_eq hfS
    (finiteAdelicUnitaryGroup.cut_mem_supportedOn hS _) g

/-- **Rational Levi lifts whose cuts fix `f`.** Let `D` split a hyperbolic plane off `V` with
complement `V₀`, `S` a nonempty set of finite places stable under conjugation, and `f` a continuous
function on `G(V)`, left invariant under `Γ_V` and right invariant under the finite points
supported on `S`. Then every rational point `γ` of `U(V₀)` has a Levi lift `m(t, γ)`, with
`t ∈ GL_1(E)`, such that for every conjugation-stable set `R` of finite places left translation by
the cut of `m(t, γ)` along `R` fixes `f`. -/
theorem exists_forall_apply_cut_rationalEmbedding_levi_mul_eq_of_supportedOn
    (D : IsotropicSplitting V.gram V₀.gram Unit)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (hSne : S.Nonempty)
    {X : Type*} [TopologicalSpace X] [T1Space X] {f : adelicUnitaryGroup E s → X}
    (hf : Continuous f) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hfS : ∀ h ∈ finiteAdelicUnitaryGroup.supportedOn E n S, ∀ g,
      f (g * adelicUnitaryGroup.ofFinite E s h) = f g)
    (γ : unitaryGroupOf V₀.gram) :
    ∃ t : GL Unit E, ∀ (R : Set (HeightOneSpectrum (𝓞 E))) (hR : conjPlace ⁻¹' R = R) g,
      f (adelicUnitaryGroup.cut E s R hR (V.rationalEmbedding (D.levi (t, γ))) * g) = f g := by
  -- The unipotent elements are written with a purely imaginary unit, which every CM field has.
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j, hj⟩ : ∃ j : Eˣ, star (j : E) = -j :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  exact D.exists_forall_apply_cut_rationalEmbedding_levi_mul_eq hj
    (fun c b ↦ D.apply_adelicUnipotent_mul_eq hj hS hSne hf hΓ hfS (0, c) (0, b))
    (fun c b ↦ D.swap.apply_adelicUnipotent_mul_eq hj hS hSne hf hΓ hfS (0, c) (0, b)) γ

end IsotropicSplitting

end TauCeti
