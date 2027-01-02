/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Action
public import TauCeti.NumberTheory.NumberField.PlacesOver.Basic
public import TauCeti.NumberTheory.NumberField.PlacesOver.Relative
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction

import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.InfinitePlace.Action

/-!
# Conjugate absolute values over a place

Let `F / K` be a Galois extension and `v` a place of `K`. The Galois group `F ≃ₐ[K] F` acts on the
absolute values of `F` by `σ • w = w ∘ σ⁻¹` (`AbsoluteValue.instMulAction`), preserving
those that lie over `v`. This file proves that it permutes them transitively:

* Above an infinite place `v` (for any Galois field extension `F / K`), any two absolute values of
  `F` lying over `v` are infinite places of `F` with the same restriction to `K`, hence conjugate
  under `F ≃ₐ[K] F` (`NumberField.exists_smul_eq_of_liesOver_infinitePlace`,
  `NumberField.setOf_liesOver_infinitePlace_eq_orbit`).
* Above a finite place `v` of a number field `K`, any two absolute values of `F` lying over `v`
  are conjugate (`NumberField.exists_smul_eq_of_liesOver_finitePlace`,
  `NumberField.setOf_liesOver_finitePlace_eq_orbit`), even though they are in general real powers
  of finite places of `F` rather than finite places themselves.
* Together these give `NumberField.exists_smul_eq_of_liesOver` and
  `NumberField.setOf_liesOver_eq_orbit` for any base place satisfying
  `IsInfinitePlace v ∨ IsFinitePlace v`.
* For any extension of number fields, `NumberField.conjPair w' u` selects the place `v` of `K`
  below an infinite or finite place `u` of `F` (`NumberField.InfinitePlace.conjPair_fst`,
  `NumberField.FinitePlace.conjPair_fst`). If `F / K` is Galois and `w' v` lies over `v`, it also
  chooses an automorphism carrying `w' v` to the infinite place itself
  (`NumberField.conjPair_infinitePlace`) or to the local-degree root `W.relativeAbsValue K` of a
  finite place `W` (`NumberField.conjPair_finitePlace`).
* In a quadratic extension the finite places above `v` are one of them and its conjugate
  (`IsDedekindDomain.HeightOneSpectrum.liesOver_iff_eq_or_eq_smul`).

## Implementation notes

At a finite place `v = FinitePlace.mk 𝔭`, an absolute value `w` lying over `v` is determined by
its prime `{y ∈ 𝓞 F | w y < 1}` (`NumberField.eq_of_liesOver_of_forall_apply_lt_one_iff`), and the
prime of `σ • w` is the image under `σ` of the prime of `w`, reducing transitivity to
`Ideal.exists_smul_eq_of_isGaloisGroup`. The finite-place transitivity statement along this route
follows Ralf Stephan's `rwst/Subspace-Theorems` at `09835cb23557ae5ae0cf55a9c4ab9055f5d60338`,
file `DiophantineApproximation/ConjugatePlaces.lean` (Apache 2.0). At an infinite place,
`NumberField.existsUnique_infinitePlace_of_liesOver` reduces directly to Mathlib's
`NumberField.InfinitePlace.exists_smul_eq_of_comap_eq` via `NumberField.InfinitePlace.coe_smul`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  §1.3, Corollaries 1.3.2 and 1.3.5.
-/

public section

open AbsoluteValue IsDedekindDomain Pointwise

namespace NumberField

section Field

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsGalois K F]

/-- **Conjugate absolute values over an infinite place.** Let `F / K` be a Galois field extension
and `v` an infinite place of `K`. Any two absolute values of `F` lying over `v` are conjugate
under `F ≃ₐ[K] F`. -/
theorem exists_smul_eq_of_liesOver_infinitePlace (v : InfinitePlace K)
    (w₁ w₂ : AbsoluteValue F ℝ) [w₁.LiesOver v.val] [w₂.LiesOver v.val] :
    ∃ σ : F ≃ₐ[K] F, σ • w₁ = w₂ := by
  obtain ⟨u₁, _, rfl⟩ := (existsUnique_infinitePlace_of_liesOver v w₁).exists
  obtain ⟨u₂, _, rfl⟩ := (existsUnique_infinitePlace_of_liesOver v w₂).exists
  obtain ⟨σ, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
    ((InfinitePlace.LiesOver.comap_eq u₁ v).trans (InfinitePlace.LiesOver.comap_eq u₂ v).symm)
  exact ⟨σ, (InfinitePlace.coe_smul σ u₁).symm⟩

/-- Let `F / K` be a Galois field extension and `v` an infinite place of `K`. The absolute values
of `F` lying over `v` form a single orbit of `F ≃ₐ[K] F`. -/
theorem setOf_liesOver_infinitePlace_eq_orbit (v : InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.val] :
    {w' : AbsoluteValue F ℝ | w'.LiesOver v.val} = MulAction.orbit (F ≃ₐ[K] F) w := by
  ext w'
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  refine ⟨fun _ ↦ exists_smul_eq_of_liesOver_infinitePlace v w w', ?_⟩
  rintro ⟨σ, rfl⟩
  infer_instance

end Field

section NumberField

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]

/-- **Conjugate absolute values over a finite place.** Let `F / K` be a Galois extension of number
fields and `v` a finite place of `K`. Any two absolute values of `F` lying over `v` are conjugate
under `F ≃ₐ[K] F`. -/
theorem exists_smul_eq_of_liesOver_finitePlace [IsGalois K F] (v : FinitePlace K)
    (w₁ w₂ : AbsoluteValue F ℝ) [w₁.LiesOver v.val] [w₂.LiesOver v.val] :
    ∃ σ : F ≃ₐ[K] F, σ • w₁ = w₂ := by
  obtain ⟨𝔭, rfl⟩ : ∃ 𝔭, FinitePlace.mk 𝔭 = v := ⟨_, v.mk_maximalIdeal⟩
  obtain ⟨𝔓₁, h𝔓₁, hw₁⟩ := exists_liesOver_forall_mem_iff_apply_lt_one (𝔭 := 𝔭) (w := w₁)
  obtain ⟨𝔓₂, h𝔓₂, hw₂⟩ := exists_liesOver_forall_mem_iff_apply_lt_one (𝔭 := 𝔭) (w := w₂)
  obtain ⟨σ, hσ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup 𝔭.asIdeal 𝔓₁.asIdeal 𝔓₂.asIdeal (F ≃ₐ[K] F)
  refine ⟨σ, eq_of_liesOver_of_forall_apply_lt_one_iff (𝔭 := 𝔭) fun y ↦ ?_⟩
  -- Transport the prime of `w₁` to the prime of `w₂` along `σ`.
  rw [← hw₂, ← hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hw₁]
  -- The action of `σ⁻¹` on `𝓞 F` is the restriction of its action on `F`.
  simp only [AbsoluteValue.smul_apply, AlgEquiv.smul_def, AlgEquiv.aut_inv,
    algebraMap_smul_eq_apply]

/-- Let `F / K` be a Galois extension of number fields and `v` a finite place of `K`. The absolute
values of `F` lying over `v` form a single orbit of `F ≃ₐ[K] F`. -/
theorem setOf_liesOver_finitePlace_eq_orbit [IsGalois K F] (v : FinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.val] :
    {w' : AbsoluteValue F ℝ | w'.LiesOver v.val} = MulAction.orbit (F ≃ₐ[K] F) w := by
  ext w'
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  refine ⟨fun _ ↦ exists_smul_eq_of_liesOver_finitePlace v w w', ?_⟩
  rintro ⟨σ, rfl⟩
  infer_instance

/-- **Conjugate absolute values over a place.** In a Galois extension `F / K` of number fields, any
two absolute values of `F` lying over the same infinite or finite place of `K` are conjugate under
`F ≃ₐ[K] F`. -/
theorem exists_smul_eq_of_liesOver [IsGalois K F] {v : AbsoluteValue K ℝ}
    (hv : IsInfinitePlace v ∨ IsFinitePlace v)
    (w₁ w₂ : AbsoluteValue F ℝ) [w₁.LiesOver v] [w₂.LiesOver v] :
    ∃ σ : F ≃ₐ[K] F, σ • w₁ = w₂ := by
  rcases hv with hinf | hfin
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp hinf
    exact exists_smul_eq_of_liesOver_infinitePlace v' w₁ w₂
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp hfin
    exact exists_smul_eq_of_liesOver_finitePlace v' w₁ w₂

/-- In a Galois extension `F / K` of number fields, the absolute values of `F` lying over a given
infinite or finite place of `K` form a single orbit of `F ≃ₐ[K] F`. -/
theorem setOf_liesOver_eq_orbit [IsGalois K F] {v : AbsoluteValue K ℝ}
    (hv : IsInfinitePlace v ∨ IsFinitePlace v)
    (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    {w' : AbsoluteValue F ℝ | w'.LiesOver v} = MulAction.orbit (F ≃ₐ[K] F) w := by
  ext w'
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  refine ⟨fun _ ↦ exists_smul_eq_of_liesOver hv w w', ?_⟩
  rintro ⟨σ, rfl⟩
  infer_instance

/-! ### Conjugating automorphisms chosen place by place -/

section conjPair

open Classical in
/-- At an infinite or finite place `u` of `F`, the first component is the place `v` of `K` below
it. The second component is an automorphism of `F / K` carrying `w' v` to the absolute value
that `u` induces over `v`, when one exists. The target is `u` itself at an infinite place and
its local-degree root at a finite place. The second component defaults to the identity, and
the first component at an absolute value outside the two kinds of places is `u.under K`. -/
noncomputable def conjPair (w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (u : AbsoluteValue F ℝ) :
    AbsoluteValue K ℝ × (F ≃ₐ[K] F) :=
  if h : ∃ p : AbsoluteValue K ℝ × (F ≃ₐ[K] F),
      (∃ (W : InfinitePlace F) (v : InfinitePlace K), W.val = u ∧ v.val = p.1 ∧ W.LiesOver v ∧
        p.2 • w' v.val = W.val) ∨
      (∃ (W : FinitePlace F) (v : FinitePlace K), W.val = u ∧ v.val = p.1 ∧ W.LiesOver v ∧
        p.2 • w' v.val = W.relativeAbsValue K)
  then h.choose
  else if hfin : ∃ W : FinitePlace F, W.val = u then ((hfin.choose.under K).val, 1)
  else (u.under K, 1)

variable {w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ}

/-- The defining property of `conjPair` at an absolute value for which some pair exists. -/
private theorem conjPair_spec {u : AbsoluteValue F ℝ}
    (h : ∃ p : AbsoluteValue K ℝ × (F ≃ₐ[K] F),
      (∃ (W : InfinitePlace F) (v : InfinitePlace K), W.val = u ∧ v.val = p.1 ∧ W.LiesOver v ∧
        p.2 • w' v.val = W.val) ∨
      (∃ (W : FinitePlace F) (v : FinitePlace K), W.val = u ∧ v.val = p.1 ∧ W.LiesOver v ∧
        p.2 • w' v.val = W.relativeAbsValue K)) :
    (∃ (W : InfinitePlace F) (v : InfinitePlace K), W.val = u ∧ v.val = (conjPair w' u).1 ∧
        W.LiesOver v ∧ (conjPair w' u).2 • w' v.val = W.val) ∨
      (∃ (W : FinitePlace F) (v : FinitePlace K), W.val = u ∧ v.val = (conjPair w' u).1 ∧
        W.LiesOver v ∧ (conjPair w' u).2 • w' v.val = W.relativeAbsValue K) := by
  unfold conjPair
  split_ifs
  exact h.choose_spec

/-- At an infinite place `W` above `v`, the first component of `conjPair` is `v`. -/
theorem InfinitePlace.conjPair_fst (W : InfinitePlace F) (v : InfinitePlace K) [W.LiesOver v] :
    (conjPair w' W.val).1 = v.val := by
  unfold conjPair
  split
  · rename_i h
    rcases h.choose_spec with ⟨W₀, v₀, hW, hv, hWv, -⟩ | ⟨W₀, -, hW, -, -, -⟩
    · obtain rfl : W₀ = W := Subtype.ext hW
      calc
        _ = v₀.val := hv.symm
        _ = W₀.val.under K := (AbsoluteValue.LiesOver.under_eq W₀.val v₀.val).symm
        _ = v.val := AbsoluteValue.LiesOver.under_eq W₀.val v.val
    · exact (FinitePlace.val_ne_infinitePlace_val W₀ W hW).elim
  · split
    · rename_i hfin
      exact (FinitePlace.val_ne_infinitePlace_val hfin.choose W hfin.choose_spec).elim
    · exact AbsoluteValue.LiesOver.under_eq W.val v.val

/-- At a finite place `W` above `v`, the first component of `conjPair` is `v`. -/
theorem FinitePlace.conjPair_fst (W : FinitePlace F) (v : FinitePlace K) [W.LiesOver v] :
    (conjPair w' W.val).1 = v.val := by
  unfold conjPair
  split
  · rename_i h
    rcases h.choose_spec with ⟨W₀, -, hW, -, -, -⟩ | ⟨W₀, v₀, hW, hv, hWv, -⟩
    · exact (FinitePlace.val_ne_infinitePlace_val W W₀ hW.symm).elim
    · obtain rfl : W₀ = W := Subtype.ext hW
      rw [← hv, FinitePlace.eq_of_liesOver (w := W₀) (v₁ := v₀) (v₂ := v)]
  · have hfin : ∃ W₀ : FinitePlace F, W₀.val = W.val := ⟨W, rfl⟩
    rw [dite_eq_left hfin, Subtype.ext hfin.choose_spec,
      FinitePlace.eq_of_liesOver (w := W) (v₁ := W.under K) (v₂ := v)]

/-- At an infinite place `W` of `F` above `v`, with `w' v` lying over `v`, the place of `K` chosen
by `conjPair` is `v`, and its automorphism carries `w' v` to `W`. -/
theorem conjPair_infinitePlace [IsGalois K F] (W : InfinitePlace F) (v : InfinitePlace K)
    [W.LiesOver v] (hw : (w' v.val).LiesOver v.val) :
    (conjPair w' W.val).1 = v.val ∧ (conjPair w' W.val).2 • w' v.val = W.val := by
  have hbase := W.conjPair_fst (w' := w') v
  refine ⟨hbase, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_liesOver_infinitePlace v (w' v.val) W.val
  rcases conjPair_spec (w' := w') ⟨(v.val, σ), .inl ⟨W, v, rfl, rfl, inferInstance, hσ⟩⟩ with
    ⟨W₀, v₀, hW, hv, -, hσ₀⟩ | ⟨W₀, v₀, hW, -, -, -⟩
  · simpa only [hW, hv.trans hbase] using hσ₀
  · exact absurd hW (FinitePlace.val_ne_infinitePlace_val W₀ W)

/-- At a finite place `W` of `F` above `v`, with `w' v` lying over `v`, the place of `K` chosen by
`conjPair` is `v`, and its automorphism carries `w' v` to the local-degree root of `W`. -/
theorem conjPair_finitePlace [IsGalois K F] (W : FinitePlace F) (v : FinitePlace K) [W.LiesOver v]
    (hw : (w' v.val).LiesOver v.val) :
    (conjPair w' W.val).1 = v.val ∧ (conjPair w' W.val).2 • w' v.val = W.relativeAbsValue K := by
  have hbase := W.conjPair_fst (w' := w') v
  refine ⟨hbase, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_liesOver_finitePlace v (w' v.val) (W.relativeAbsValue K)
  rcases conjPair_spec (w' := w') ⟨(v.val, σ), .inr ⟨W, v, rfl, rfl, inferInstance, hσ⟩⟩ with
    ⟨W₀, -, hW, -, -, -⟩ | ⟨W₀, v₀, hW, hv, -, hσ₀⟩
  · exact absurd hW.symm (FinitePlace.val_ne_infinitePlace_val W W₀)
  · obtain rfl : W₀ = W := Subtype.ext hW
    simpa only [hv.trans hbase] using hσ₀

end conjPair

end NumberField

section Quadratic

open scoped NumberField

/-- **The places above a place in a quadratic extension** `F / K`: if `σ` is a nontrivial
automorphism and `w` is a finite place of `F` above `v`, then the places above `v` are `w` and
`σ w`, which may be equal. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.liesOver_iff_eq_or_eq_smul {K F : Type*}
    [Field K] [Field F] [Algebra K F] [Algebra.IsQuadraticExtension K F] {σ : F ≃ₐ[K] F}
    (hσ : σ ≠ 1) {v : HeightOneSpectrum (𝓞 K)} (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] {w' : HeightOneSpectrum (𝓞 F)} :
    w'.asIdeal.LiesOver v.asIdeal ↔ w' = w ∨ w' = σ • w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : Algebra.IsInvariant (𝓞 K) (𝓞 F) (F ≃ₐ[K] F) := ⟨fun x hx ↦ by
      obtain ⟨y, hy⟩ := (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self K F
        hσ).2 (congrArg (algebraMap (𝓞 F) F) (hx σ))
      exact ⟨⟨y, isIntegral_algebraMap_iff.1 (by rw [hy]; exact x.isIntegral_coe)⟩,
        RingOfIntegers.ext hy⟩⟩
    obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 F) (F ≃ₐ[K] F)
      w.asIdeal w'.asIdeal ((w.asIdeal.over_def v.asIdeal).symm.trans h.over)
    rw [← HeightOneSpectrum.asIdeal_smul] at hτ
    obtain rfl | rfl := Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K F hσ τ
    · exact .inl (by rw [HeightOneSpectrum.ext hτ, one_smul])
    · exact .inr (HeightOneSpectrum.ext hτ)
  · rintro (rfl | rfl)
    · infer_instance
    · rw [HeightOneSpectrum.asIdeal_smul]
      infer_instance

end Quadratic

end NumberField
