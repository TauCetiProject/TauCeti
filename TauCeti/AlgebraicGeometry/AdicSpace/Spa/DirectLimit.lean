/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.RingTheory.Huber.Completion.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.DirectLimit
public import TauCeti.RingTheory.Huber.DirectLimit
public import TauCeti.RingTheory.Huber.Continuous.OfCofinal
public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The adic spectrum of a directed colimit of Huber pairs

Let `(Aᵢ, Aᵢ⁺)` be a directed system of topological rings with plus rings, with continuous
transition maps `tᵢⱼ` carrying `Aᵢ⁺` into `Aⱼ⁺`, and let `φᵢ : Aᵢ → L` be continuous ring
homomorphisms into a topological ring `L` with a plus ring `L⁺`, exhibiting `L` as the colimit
of the rings `Aᵢ` and `L⁺` as the union of the images of the `Aᵢ⁺`. Assume that `L` has a pair
of definition `(L₀, I)` whose ideal of definition `I` consists of images of topologically
nilpotent elements of the stages. For a filtered colimit of Tate pairs with compatible rings of
definition `A_{i,0}` containing a common pseudouniformiser `ϖ`, topologised so that
`L₀ = colim A_{i,0}` is open with its `ϖ`-adic topology, this holds with `I = ϖ L₀`: an element
`ϖ c` with `c` coming from `A_{j,0}` is the image of a topologically nilpotent element of a
later stage (`TauCeti.Huber.exists_isTopologicallyNilpotent_eq_of_mem_idealOfDefinition`).

Then a point of `Spv L` lies in `Spa(L, L⁺)` exactly when all its pullbacks lie in the
`Spa(Aᵢ, Aᵢ⁺)` (`TauCeti.ValuationSpectrum.mem_spa_iff_forall_comap_mem_spa`). The key step is
that continuity of a valuation on `L` can be tested on the stages
(`TauCeti.ValuationSpectrum.isContinuous_of_forall_isContinuous_comap`): by Huber's criterion it
suffices that `v ≤ 1` on `I` and that `v` has cofinal values on a finite generating set of `I`,
and both are read off from continuity at a stage where the relevant elements live. Combined with
the description of `Spv L` as the inverse limit of the `Spv Aᵢ`
(`TauCeti.ValuationSpectrum.directLimitHomeomorph`), this identifies `Spa(L, L⁺)` with the
inverse limit of the adic spectra:

```text
Spa(L, L⁺) ≃ₜ lim_i Spa(Aᵢ, Aᵢ⁺),
```

the limit being realised as the subspace of compatible families in `∏ᵢ Spa(Aᵢ, Aᵢ⁺)`
(`TauCeti.ValuationSpectrum.spaDirectLimitHomeomorph`). Moreover every rational subset
`R(T/s)` of `Spa(L, L⁺)` is the preimage of a rational subset of a single stage, whose
numerators generate the unit ideal when `T` does
(`TauCeti.ValuationSpectrum.exists_spaComap_preimage_rationalSubset`).

For a colimit of Tate pairs these hypotheses are met by the `ϖ'`-adic topology on `L` and the union
of the plus rings (`TauCeti/RingTheory/Huber/DirectLimit.lean`), which gives the homeomorphism
`TauCeti.ValuationSpectrum.spaTateDirectLimitHomeomorph` with no pair of definition of `L` as
input.

## Main results

* `TauCeti.ValuationSpectrum.isContinuous_of_forall_isContinuous_comap`: continuity of a point of
  `Spv L` descends from the stages.
* `TauCeti.ValuationSpectrum.mem_spa_iff_forall_comap_mem_spa`: membership in `Spa(L, L⁺)` is
  tested on the stages.
* `TauCeti.ValuationSpectrum.isEmbedding_pi_spaComap`,
  `TauCeti.ValuationSpectrum.range_pi_spaComap`,
  `TauCeti.ValuationSpectrum.spaDirectLimitHomeomorph`: `Spa(L, L⁺)` is homeomorphic to the
  inverse limit of the `Spa(Aᵢ, Aᵢ⁺)`.
* `TauCeti.ValuationSpectrum.spaCompletedDirectLimitHomeomorph`: under the hypotheses of
  `spaDirectLimitHomeomorph`, for a Huber ring with a compatible uniform structure, the same
  comparison holds after taking the integral closure of the plus ring and completing the pair.
* `TauCeti.ValuationSpectrum.spaTateDirectLimitHomeomorph`: the same for a colimit of Tate pairs
  with the `ϖ'`-adic topology.
* `TauCeti.ValuationSpectrum.exists_spaComap_preimage_rationalSubset`: rational subsets of
  `Spa(L, L⁺)` come from a finite stage.

## References

* P. Scholze, J. Weinstein, *Moduli of p-divisible groups*, §2.4, Proposition 2.4.2.
* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Proposition 7.48.

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.6, Remark 2.6.3.
* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, §7.2, Remark 7.11(1) and Theorem 7.10.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, proof of Lemma 6.13(ii).
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology Valuation

variable {ι : Type*} [Preorder ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  [∀ i, TopologicalSpace (A i)] {t : ∀ i j, i ≤ j → A i →+* A j}
  {L : Type*} [CommRing L] [TopologicalSpace L] {φ : ∀ i, A i →+* L}

section Continuity

variable [IsDirectedOrder ι] (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
  (hcover : ∀ x : L, ∃ i a, φ i a = x)

include hφt hcover in
/-- **Continuity of a valuation on a colimit descends from the stages.** Let `L` be the colimit
of a directed system of topological rings `Aᵢ` with continuous transition maps, and let
`(L₀, I)` be a pair of definition of `L` whose ideal of definition consists of images of
topologically nilpotent elements of the stages. A point of `Spv L` whose pullbacks to all the
`Aᵢ` are continuous is continuous. -/
theorem isContinuous_of_forall_isContinuous_comap [∀ i, ContinuousConstSMul (A i)ᵐᵒᵖ (A i)]
    [SeparatelyContinuousAdd L] (ht : ∀ i j (h : i ≤ j), Continuous (t i j h))
    (P : Huber.PairOfDefinition L)
    (hP : ∀ a ∈ P.idealOfDefinition, ∃ i, ∃ y : A i, IsTopologicallyNilpotent y ∧ φ i y = a)
    {v : Spv L} (hv : ∀ i, (comap (φ i) v).IsContinuous) : v.IsContinuous := by
  classical
  have hw : ∀ i, (v.valuation.comap (φ i)).IsContinuous := fun i ↦ by
    simpa only [← ofValuation_valuation v, comap_ofValuation, isContinuous_ofValuation_iff]
      using hv i
  -- By Huber's criterion it suffices that `v ≤ 1` on `I` and that `v` has cofinal values on a
  -- finite generating set of `I`. An element of `I` is the image of a topologically nilpotent
  -- `y ∈ Aᵢ`, at which the continuous pullback is `< 1`. For cofinality, a positive element of
  -- the value group of `v` is a ratio `v(r)/v(u)`; at a stage where `y`, `r` and `u` all live,
  -- the continuous pullback makes `{x | v(x) < v(r)/v(u)}` open, so it contains a power of the
  -- image of `y`.
  obtain ⟨s, hs⟩ := P.fg_idealOfDefinition
  refine (isContinuous_def v).mpr (P.isContinuous_of_forall_cofinalValue v.valuation hs
    (fun a ha ↦ ?_) fun x hx ↦ ?_)
  · obtain ⟨i, y, hy, hya⟩ := hP a ha
    rw [← hya]
    exact ((hw i).lt_one_of_isTopologicallyNilpotent hy).le
  · obtain ⟨i, y, hy, hyx⟩ := hP x (hs ▸ Ideal.subset_span hx)
    rw [cofinalValue_iff]
    intro γ hγ
    obtain ⟨r, u, hr, hu, hru⟩ := v.valuation.exists_div_eq_of_unit (Units.mk0 γ hγ.ne')
    simp only [Units.val_mk0] at hru
    -- move `y`, a lift of `r` and a lift of `u` to a common stage `m`
    obtain ⟨j, g, hg⟩ := DirectLimit.exists_lift hφt hcover {r, u}
    obtain ⟨r', u', rfl, rfl⟩ : ∃ r' u' : A j, φ j r' = r ∧ φ j u' = u :=
      ⟨g r, g u, hg r (by simp), hg u (by simp)⟩
    obtain ⟨m, him, hjm⟩ := directed_of (· ≤ ·) i j
    have hu' : v.valuation.comap (φ m) (t j m hjm u') ≠ 0 := by
      simpa only [comap_apply, hφt] using hu.ne'
    obtain ⟨n, hn⟩ := exists_pow_lt_of_isTopologicallyNilpotent
      (((hw m).isOpen_lt_div (t j m hjm r') hu').mem_nhds
        (by simpa using pos_iff_ne_zero.mpr (div_ne_zero
          (by simpa only [comap_apply, hφt] using hr.ne') hu')))
      (hy.map (ht i m him))
    refine ⟨n, ?_⟩
    have hemb : MonoidWithZeroHom.ValueGroup₀.embedding γ =
        v.valuation (φ j r') / v.valuation (φ j u') := by
      rw [← hru, map_div₀, embedding_restrict, embedding_restrict]
    rw [← map_pow, restrict_lt_iff_lt_embedding, hemb, map_pow, ← hyx]
    simpa only [comap_apply, hφt] using hn

end Continuity

section Spa

variable (Aplus : ∀ i, Subring (A i)) (Lplus : Subring L)
  (hφc : ∀ i, Continuous (φ i)) (hφplus : ∀ i, ∀ a ∈ Aplus i, φ i a ∈ Lplus)

include hφc hφplus in
/-- **Membership in the adic spectrum of a colimit is tested on the stages.** Under the
hypotheses of `isContinuous_of_forall_isContinuous_comap`, if moreover `L⁺` is the union of the
images of the `Aᵢ⁺`, a point of `Spv L` lies in `Spa(L, L⁺)` exactly when its pullback along
every `φᵢ` lies in `Spa(Aᵢ, Aᵢ⁺)`. -/
theorem mem_spa_iff_forall_comap_mem_spa [IsDirectedOrder ι]
    [∀ i, ContinuousConstSMul (A i)ᵐᵒᵖ (A i)] [SeparatelyContinuousAdd L]
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x) (ht : ∀ i j (h : i ≤ j), Continuous (t i j h))
    (P : Huber.PairOfDefinition L)
    (hP : ∀ a ∈ P.idealOfDefinition, ∃ i, ∃ y : A i, IsTopologicallyNilpotent y ∧ φ i y = a)
    (hLplus : ∀ x ∈ Lplus, ∃ i, ∃ a ∈ Aplus i, φ i a = x) (v : Spv L) :
    v ∈ spa Lplus ↔ ∀ i, comap (φ i) v ∈ spa (Aplus i) := by
  refine ⟨fun hv i ↦ comap_mem_spa (hφc i) (hφplus i) hv, fun hv ↦ ?_⟩
  refine (mem_spa_iff Lplus v).mpr ⟨isContinuous_of_forall_isContinuous_comap hφt hcover ht P hP
    fun i ↦ ((mem_spa_iff _ _).mp (hv i)).1, fun x hx ↦ ?_⟩
  obtain ⟨i, a, ha, rfl⟩ := hLplus x hx
  simpa only [comap_vle, map_one] using ((mem_spa_iff _ _).mp (hv i)).2 a ha

variable [IsDirectedOrder ι] (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
  (hcover : ∀ x : L, ∃ i a, φ i a = x)

include hφt hcover in
/-- **The adic spectrum of a colimit embeds into the product of the adic spectra of the stages.**
If every element of `L` comes from some stage, the map
`Spa(L, L⁺) → ∏ᵢ Spa(Aᵢ, Aᵢ⁺)` given by the pullbacks along the `φᵢ` is a topological embedding.
-/
theorem isEmbedding_pi_spaComap :
    IsEmbedding fun (v : spa Lplus) i ↦ spaComap (φ i) (hφc i) (Aplus i) Lplus (hφplus i) v := by
  refine (IsEmbedding.of_comp_iff (IsEmbedding.piMap fun i ↦ IsEmbedding.subtypeVal)).mp ?_
  have hcomp : (Pi.map fun i ↦ Subtype.val) ∘
      (fun (v : spa Lplus) i ↦ spaComap (φ i) (hφc i) (Aplus i) Lplus (hφplus i) v) =
        (fun (v : Spv L) i ↦ comap (φ i) v) ∘ Subtype.val :=
    funext fun v ↦ funext fun i ↦ spaComap_val _ _ _ _ _ v
  rw [hcomp]
  exact (isEmbedding_pi_comap hφt hcover).comp IsEmbedding.subtypeVal

variable [∀ i, ContinuousConstSMul (A i)ᵐᵒᵖ (A i)] [SeparatelyContinuousAdd L]
  (ht : ∀ i j (h : i ≤ j), Continuous (t i j h))
  (htplus : ∀ i j (h : i ≤ j), ∀ a ∈ Aplus i, t i j h a ∈ Aplus j)
  [DirectedSystem A fun i j h ↦ t i j h]
  (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
  (P : Huber.PairOfDefinition L)
  (hP : ∀ a ∈ P.idealOfDefinition, ∃ i, ∃ y : A i, IsTopologicallyNilpotent y ∧ φ i y = a)
  (hLplus : ∀ x ∈ Lplus, ∃ i, ∃ a ∈ Aplus i, φ i a = x)

include hφt hcover ht hker hP hLplus in
/-- **The compatible families of points of the adic spectra are the points of the colimit.**
Under the hypotheses of `mem_spa_iff_forall_comap_mem_spa`, and if `L` is the colimit of the
directed system of rings `(Aᵢ, tᵢⱼ)`, the image of `Spa(L, L⁺) → ∏ᵢ Spa(Aᵢ, Aᵢ⁺)` is the set of
families compatible with the maps `Spa(Aⱼ, Aⱼ⁺) → Spa(Aᵢ, Aᵢ⁺)` induced by the `tᵢⱼ`. -/
theorem range_pi_spaComap :
    Set.range (fun (v : spa Lplus) i ↦ spaComap (φ i) (hφc i) (Aplus i) Lplus (hφplus i) v) =
      {w : ∀ i, spa (Aplus i) | ∀ i j (h : i ≤ j),
        spaComap (t i j h) (ht i j h) (Aplus i) (Aplus j) (htplus i j h) (w j) = w i} := by
  refine Set.Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨v, rfl⟩ i j h
    refine Subtype.ext ?_
    simp only [spaComap_val]
    exact comap_comap_of_comp_eq hφt h v.val
  have hw' : (fun i ↦ (w i).val) ∈
      {w : ∀ i, Spv (A i) | ∀ i j (h : i ≤ j), comap (t i j h) (w j) = w i} :=
    fun i j h ↦ (spaComap_val _ _ _ _ _ _).symm.trans (congrArg Subtype.val (hw i j h))
  rw [← range_pi_comap hφt hcover hker] at hw'
  obtain ⟨v, hv⟩ := hw'
  have hvi : ∀ i, comap (φ i) v = (w i).val := fun i ↦ congr_fun hv i
  have hmem : v ∈ spa Lplus :=
    (mem_spa_iff_forall_comap_mem_spa Aplus Lplus hφc hφplus hφt hcover ht P hP hLplus v).mpr
      fun i ↦ hvi i ▸ (w i).property
  exact ⟨⟨v, hmem⟩, funext fun i ↦ Subtype.ext ((spaComap_val _ _ _ _ _ _).trans (hvi i))⟩

/-- **The adic spectrum of a directed colimit of Huber pairs is the inverse limit of the adic
spectra of the stages.** Under the hypotheses of `range_pi_spaComap`, pulling back along the
`φᵢ` is a homeomorphism of `Spa(L, L⁺)` onto the space of compatible families of points of the
`Spa(Aᵢ, Aᵢ⁺)`. -/
noncomputable def spaDirectLimitHomeomorph :
    spa Lplus ≃ₜ {w : ∀ i, spa (Aplus i) | ∀ i j (h : i ≤ j),
      spaComap (t i j h) (ht i j h) (Aplus i) (Aplus j) (htplus i j h) (w j) = w i} :=
  (isEmbedding_pi_spaComap Aplus Lplus hφc hφplus hφt hcover).toHomeomorph.trans
    (Homeomorph.setCongr
      (range_pi_spaComap Aplus Lplus hφc hφplus hφt hcover ht htplus hker P hP hLplus))

/-- The `i`-th coordinate of `spaDirectLimitHomeomorph` is the pullback along `φᵢ`. -/
@[simp]
theorem spaDirectLimitHomeomorph_apply_coe (v : spa Lplus) (i : ι) :
    (spaDirectLimitHomeomorph Aplus Lplus hφc hφplus hφt hcover ht htplus hker P hP hLplus v :
      ∀ i, spa (Aplus i)) i = spaComap (φ i) (hφc i) (Aplus i) Lplus (hφplus i) v :=
  (rfl)

/-- The point of `Spa(L, L⁺)` glued from a compatible family pulls back to the `i`-th member of
the family along `φᵢ`. -/
@[simp]
theorem spaComap_spaDirectLimitHomeomorph_symm_apply
    (w : {w : ∀ i, spa (Aplus i) | ∀ i j (h : i ≤ j),
      spaComap (t i j h) (ht i j h) (Aplus i) (Aplus j) (htplus i j h) (w j) = w i}) (i : ι) :
    spaComap (φ i) (hφc i) (Aplus i) Lplus (hφplus i)
        ((spaDirectLimitHomeomorph Aplus Lplus hφc hφplus hφt hcover ht htplus hker P hP
          hLplus).symm w) = (w : ∀ i, spa (Aplus i)) i := by
  rw [← spaDirectLimitHomeomorph_apply_coe Aplus Lplus hφc hφplus hφt hcover ht htplus hker P hP
    hLplus, Homeomorph.apply_symm_apply]

end Spa

section Completion

open Huber UniformSpace

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  {ψ : ∀ i, A i →+* R} (Aplus : ∀ i, Subring (A i)) (Rplus : Subring R)
  (hψc : ∀ i, Continuous (ψ i)) (hψplus : ∀ i, ∀ a ∈ Aplus i, ψ i a ∈ Rplus)
  [IsDirectedOrder ι] (hψt : ∀ i j (h : i ≤ j) a, ψ j (t i j h a) = ψ i a)
  (hcover : ∀ x : R, ∃ i a, ψ i a = x) [∀ i, ContinuousConstSMul (A i)ᵐᵒᵖ (A i)]
  (ht : ∀ i j (h : i ≤ j), Continuous (t i j h))
  (htplus : ∀ i j (h : i ≤ j), ∀ a ∈ Aplus i, t i j h a ∈ Aplus j)
  [DirectedSystem A fun i j h ↦ t i j h]
  (hker : ∀ i (a b : A i), ψ i a = ψ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
  (P : Huber.PairOfDefinition R)
  (hP : ∀ a ∈ P.idealOfDefinition, ∃ i, ∃ y : A i, IsTopologicallyNilpotent y ∧ ψ i y = a)
  (hRplus : ∀ x ∈ Rplus, ∃ i, ∃ a ∈ Aplus i, ψ i a = x)

/-- **The adic spectrum of a completed directed colimit.** Under the hypotheses of
`spaDirectLimitHomeomorph`, let the colimit `R` be a Huber ring with a compatible uniform structure.
Let `Rplus` be the union of the images of the stage plus rings. Give the completion the closure
of the image of the integral closure of `Rplus` in `R` as plus ring. Restriction to the stages
identifies its adic spectrum with the space of compatible families of points. -/
noncomputable def spaCompletedDirectLimitHomeomorph :
    spa (completionPlus (integralClosure Rplus R).toSubring) ≃ₜ
      {w : ∀ i, spa (Aplus i) | ∀ i j (h : i ≤ j),
        spaComap (t i j h) (ht i j h) (Aplus i) (Aplus j) (htplus i j h) (w j) = w i} :=
  letI : IsHuberRing R := ⟨⟨P⟩⟩
  (spaCompletionHomeomorph _).trans ((Homeomorph.setCongr (spa_integralClosure Rplus)).trans
    (spaDirectLimitHomeomorph Aplus Rplus hψc hψplus hψt hcover ht htplus hker P hP hRplus))

/-- The valuation at stage `i` is the pullback along `Aᵢ → R → R̂`. -/
@[simp]
theorem spaCompletedDirectLimitHomeomorph_apply_coe
    (v : spa (completionPlus (integralClosure Rplus R).toSubring)) (i : ι) :
    ((spaCompletedDirectLimitHomeomorph Aplus Rplus hψc hψplus hψt hcover ht htplus hker P hP
      hRplus v : ∀ i, spa (Aplus i)) i).val = comap (Completion.coeRingHom.comp (ψ i)) v.val := by
  simp only [spaCompletedDirectLimitHomeomorph, Homeomorph.trans_apply,
    spaDirectLimitHomeomorph_apply_coe, spaComap_val, Homeomorph.setCongr_apply,
    spaCompletionHomeomorph_apply, comap_comap]

/-- Restricting the valuation glued from a compatible family to stage `i` recovers its valuation. -/
@[simp]
theorem comap_spaCompletedDirectLimitHomeomorph_symm_apply
    (w : {w : ∀ i, spa (Aplus i) | ∀ i j (h : i ≤ j),
      spaComap (t i j h) (ht i j h) (Aplus i) (Aplus j) (htplus i j h) (w j) = w i}) (i : ι) :
    comap (Completion.coeRingHom.comp (ψ i))
      ((spaCompletedDirectLimitHomeomorph Aplus Rplus hψc hψplus hψt hcover ht htplus hker P hP
        hRplus).symm w).val = ((w : ∀ i, spa (Aplus i)) i).val := by
  rw [← spaCompletedDirectLimitHomeomorph_apply_coe Aplus Rplus hψc hψplus hψt hcover ht htplus
    hker P hP hRplus, Homeomorph.apply_symm_apply]

end Completion

section Tate

open Huber Huber.DirectLimit

variable [IsDirectedOrder ι] [∀ i, IsTopologicalRing (A i)] [IsTopologicalRing L]
  [DirectedSystem A fun i j h ↦ t i j h] (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
  (hcover : ∀ x : L, ∃ i a, φ i a = x) (ht : ∀ i j (h : i ≤ j), Continuous (t i j h))
  (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
  (A₀ : ∀ i, Subring (A i)) (hA₀ : ∀ i, IsOpen (A₀ i : Set (A i))) {L₀ : Subring L}
  (hφA₀ : ∀ i, ∀ a ∈ A₀ i, φ i a ∈ L₀) (hL₀ : ∀ x ∈ L₀, ∃ i, ∃ a ∈ A₀ i, φ i a = x)
  {i₀ : ι} {ϖ : A i₀} (hϖ : IsPseudoUniformizer ϖ) {ϖ' : L₀} (hϖ' : (ϖ' : L) = φ i₀ ϖ)
  (h : (𝓝 (0 : L)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd ϖ' L n : Set L))
  (Aplus : ∀ i, Subring (A i)) (hAplus : ∀ i, ∀ a ∈ Aplus i, IsPowerBounded a)
  (hA₀plus : ∀ i, A₀ i ≤ Aplus i) (htplus : ∀ i j (h : i ≤ j), ∀ a ∈ Aplus i, t i j h a ∈ Aplus j)
  (Lplus : Subring L) (hφplus : ∀ i, ∀ a ∈ Aplus i, φ i a ∈ Lplus)
  (hLplus : ∀ x ∈ Lplus, ∃ i, ∃ a ∈ Aplus i, φ i a = x)

/-- **The adic spectrum of a colimit of Tate pairs is the inverse limit of the adic spectra.**
Let `L` be the colimit of a directed system of topological rings `Aᵢ` with open subrings
`A₀ᵢ ⊆ Aᵢ⁺`, where the subrings `Aᵢ⁺` consist of power-bounded elements and are preserved by
the transition maps, let `L₀` and `L⁺` be the unions of the images of the `A₀ᵢ` and of the
`Aᵢ⁺`, and give `L` the `ϖ'`-adic topology for the image `ϖ'` of a pseudouniformiser of some
stage. Then pulling back along the `φᵢ` is a homeomorphism of
`Spa(L, L⁺)` onto the space of compatible families of points of the `Spa(Aᵢ, Aᵢ⁺)`.

This is `spaDirectLimitHomeomorph` for the pair of definition `(L₀, ϖ' L₀)` of `L`, whose ideal of
definition consists of images of topologically nilpotent elements of the stages. Its rational
subsets come from a finite stage by `exists_spaComap_preimage_rationalSubset`, the maps `φᵢ`
being continuous by `TauCeti.Huber.DirectLimit.continuous_of_hasBasis`. -/
noncomputable def spaTateDirectLimitHomeomorph :
    spa Lplus ≃ₜ {w : ∀ i, spa (Aplus i) | ∀ i j (h : i ≤ j),
      spaComap (t i j h) (ht i j h) (Aplus i) (Aplus j) (htplus i j h) (w j) = w i} :=
  haveI := isLocalization_away hφt ht A₀ hA₀ hφA₀ hϖ hϖ' hcover
  spaDirectLimitHomeomorph Aplus Lplus (continuous_of_hasBasis hφt ht A₀ hA₀ hφA₀ hϖ hϖ' h)
    hφplus hφt hcover ht htplus hker
    (.ofIsPseudoUniformizer _ (isOpen_range_algebraMap_of_hasBasis h)
      (isBounded_range_algebraMap_of_hasBasis h) (isPseudoUniformizer_algebraMap_of_hasBasis h)
      (RingHom.mem_range_self _ ϖ'))
    (fun _ ha ↦ exists_isTopologicallyNilpotent_eq_of_mem_idealOfDefinition hφt ht Aplus hAplus
      htplus _ (fun c hc ↦ by
        rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition] at hc
        obtain ⟨c, rfl⟩ := RingHom.mem_range.mp hc
        obtain ⟨i, a, ha, hac⟩ := hL₀ c c.property
        exact ⟨i, a, hA₀plus i ha, hac⟩)
      hϖ.isTopologicallyNilpotent (fun _ ha ↦ by
        rw [PairOfDefinition.mem_ofIsPseudoUniformizer_idealOfDefinition] at ha
        simpa [Algebra.algebraMap_ofSubsemiring_apply, hϖ'] using ha) ha)
    hLplus

/-- The `i`-th coordinate of `spaTateDirectLimitHomeomorph` is the pullback along `φᵢ`. -/
@[simp]
theorem spaTateDirectLimitHomeomorph_apply_coe (v : spa Lplus) (i : ι) :
    (spaTateDirectLimitHomeomorph hφt hcover ht hker A₀ hA₀ hφA₀ hL₀ hϖ hϖ' h Aplus hAplus hA₀plus
      htplus Lplus hφplus hLplus v : ∀ i, spa (Aplus i)) i =
      spaComap (φ i) (continuous_of_hasBasis hφt ht A₀ hA₀ hφA₀ hϖ hϖ' h i) (Aplus i) Lplus
        (hφplus i) v :=
  (rfl)

/-- The point of `Spa(L, L⁺)` glued by `spaTateDirectLimitHomeomorph` from a compatible family
pulls back to the `i`-th member of the family along `φᵢ`. -/
@[simp]
theorem spaComap_spaTateDirectLimitHomeomorph_symm_apply
    (w : {w : ∀ i, spa (Aplus i) | ∀ i j (h : i ≤ j),
      spaComap (t i j h) (ht i j h) (Aplus i) (Aplus j) (htplus i j h) (w j) = w i}) (i : ι) :
    spaComap (φ i) (continuous_of_hasBasis hφt ht A₀ hA₀ hφA₀ hϖ hϖ' h i) (Aplus i) Lplus
        (hφplus i)
        ((spaTateDirectLimitHomeomorph hφt hcover ht hker A₀ hA₀ hφA₀ hL₀ hϖ hϖ' h Aplus hAplus
          hA₀plus htplus Lplus hφplus hLplus).symm w) = (w : ∀ i, spa (Aplus i)) i :=
  spaComap_spaDirectLimitHomeomorph_symm_apply ..

end Tate

section Rational

variable [IsDirectedOrder ι] (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
  (hcover : ∀ x : L, ∃ i a, φ i a = x)

variable (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)

include hφt hcover hker in
/-- **Rational subsets of the adic spectrum of a colimit come from a finite stage.** For finite
`T ⊆ L` and `s ∈ L`, there are a stage `i`, a finite `T' ⊆ Aᵢ` and `s' ∈ Aᵢ` such that the
rational subset `R(T/s)` of `Spa(L, L⁺)` is the preimage of `R(T'/s')` under
`Spa(L, L⁺) → Spa(Aᵢ, Aᵢ⁺)`. If `T` generates the unit ideal of `L`, then `T'` can be chosen to
generate the unit ideal of `Aᵢ`. -/
theorem exists_spaComap_preimage_rationalSubset (Aplus : ∀ i, Subring (A i))
    (Lplus : Subring L) (hφc : ∀ i, Continuous (φ i))
    (hφplus : ∀ i, ∀ a ∈ Aplus i, φ i a ∈ Lplus) (T : Finset L) (s : L) :
    ∃ i, ∃ (T' : Finset (A i)) (s' : A i),
      (Ideal.span (T : Set L) = ⊤ → Ideal.span (T' : Set (A i)) = ⊤) ∧
      Subtype.val ⁻¹' rationalSubset Lplus T s =
        spaComap (φ i) (hφc i) (Aplus i) Lplus (hφplus i) ⁻¹'
          (Subtype.val ⁻¹' rationalSubset (Aplus i) T' s') := by
  classical
  -- the preimage of `R(T'/s')` is `R(φᵢ(T')/φᵢ(s'))`, so it suffices to lift `T` and `s`
  suffices h : ∃ i, ∃ (T' : Finset (A i)) (s' : A i), T'.image (φ i) = T ∧ φ i s' = s ∧
      (Ideal.span (T : Set L) = ⊤ → Ideal.span (T' : Set (A i)) = ⊤) by
    obtain ⟨i, T', s', hT, hs, hspan⟩ := h
    refine ⟨i, T', s', hspan, ?_⟩
    rw [spaComap_preimage_rationalSubset, hT, hs]
  by_cases hT : Ideal.span (T : Set L) = ⊤
  · -- lift `s`, `T` and the coefficients of a relation `∑ cₓ x = 1`, then wait for the relation
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hT ▸ Submodule.mem_top : (1 : L) ∈ _)
    obtain ⟨i, g, hg⟩ := DirectLimit.exists_lift hφt hcover (insert s (T ∪ T.image c))
    have hgT : ∀ x ∈ T, φ i (g x) = x := fun x hx ↦ hg x (by simp [hx])
    have hgc : ∀ x ∈ T, φ i (g (c x)) = c x := fun x hx ↦
      hg _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem c hx)))
    have hsum : φ i (∑ x ∈ T, g (c x) * g x) = φ i 1 := by
      rw [map_sum, map_one, ← hc]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [map_mul, hgc x hx, hgT x hx, smul_eq_mul]
    obtain ⟨j, hij, hj⟩ := hker i _ _ hsum
    refine ⟨j, T.image (t i j hij ∘ g), t i j hij (g s), ?_, ?_, fun _ ↦ ?_⟩
    · rw [Finset.image_image]
      refine (Finset.image_congr fun x hx ↦ ?_).trans T.image_id
      simp only [Function.comp_apply, hφt, hgT x hx, id]
    · rw [hφt, hg s (Finset.mem_insert_self _ _)]
    · rw [Ideal.eq_top_iff_one, ← map_one (t i j hij), ← hj, map_sum]
      refine sum_mem fun x hx ↦ ?_
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_image_of_mem _ hx))
  · obtain ⟨i, g, hg⟩ := DirectLimit.exists_lift hφt hcover (insert s T)
    refine ⟨i, T.image g, g s, ?_, hg s (Finset.mem_insert_self _ _), fun h ↦ absurd h hT⟩
    rw [Finset.image_image]
    exact (Finset.image_congr fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)).trans T.image_id

end Rational

end TauCeti.ValuationSpectrum
