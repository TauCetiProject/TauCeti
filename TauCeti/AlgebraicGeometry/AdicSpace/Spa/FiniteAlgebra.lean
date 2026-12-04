/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.FiniteFibre
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.LyingOver
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Rank
import Mathlib.Topology.Algebra.Algebra
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Integral.Basic

/-!
# The adic spectrum of a finite algebra over a Tate ring

Let `A` be a Tate ring, `A⁺ ⊆ A` a subring, and `B` a finite `A`-algebra with its natural
topology (`IsModuleTopology A B`). Write `B⁺` for the integral closure of the image of `A⁺` in
`B`, the plus ring of `TauCeti.Huber.Pair.finiteAlgebra` when `A⁺` is open. This file shows that a
point `w` of `Spv B` lies in `Spa(B, B⁺)` exactly when its pullback lies in `Spa(A, A⁺)`; in other
words `Spa(B, B⁺)` is the full preimage of `Spa(A, A⁺)` in `Spv B`. Combined with the lifting of
points of valuation spectra along primes lying over their supports
(`TauCeti.ValuationSpectrum.exists_supp_eq_comap_eq`), it follows that
`Spa(B, B⁺) → Spa(A, A⁺)` hits every point whose support is the contraction of a prime of `B`
(`TauCeti.Huber.Pair.Hom.range_spaComap_of_finite`). In particular, for a finite étale morphism of
Huber pairs over a Tate ring, combining `Module.exists_isIdempotentElem_basicOpen_eq_support` with
`PrimeSpectrum.rankAtStalk_pos_iff_mem_range_comap` shows that the image of `Spa(B, B⁺)` in
`Spa(A, A⁺)` is cut out by the nonvanishing of an idempotent of `A` and is therefore clopen, and
the map is surjective when `B` is faithfully flat over `A`, which is the surjectivity clause
of the Huber pair of a finite étale algebra. Over a complete Hausdorff Tate ring every maximal
ideal of `A` is the support of a point of `Spa(A, A⁺)`
(`TauCeti.ValuationSpectrum.exists_mem_spa_supp_eq_of_isMaximal`), so for a flat (for example
finite étale) morphism, surjectivity on adic spectra forces faithful flatness
(`TauCeti.Huber.Pair.Hom.faithfullyFlat_of_surjective_spaComap`). Hence a finite étale morphism of
Huber pairs over such a base is surjective on adic spectra exactly when it is faithfully flat.

The content is the continuity of `w` given that of its pullback. Fix a pseudouniformiser `ϖ` of
`A`. The integers of the pullback of `w` form an open subring of `A`, so the integral closure `C`
of their image is open in `B` (`TauCeti.Huber.isOpen_integralClosure_map_algebraMap`) and `w ≤ 1`
on it. Hence the translates of `ϖᴺ C` are neighbourhoods on which `w` is at most `w(ϖ)ᴺ`. It
remains to see that the powers of `w(ϖ)` are cofinal at every `c ∈ B` with `w(c) ≠ 0`, which
holds because `B` is integral over `A` (`Valuation.exists_pow_lt_of_isIntegral`).

Separately, the fibres of a finite étale morphism are finite, with at most as many points over `x`
as the rank of `B` at the support of `x`. Over any base, `Spa(B, B⁺)` sits inside `Spv B`, so this
is the fibre bound for valuation spectra along finite flat ring maps
(`TauCeti.ValuationSpectrum.ncard_preimage_comap_singleton_le_rankAtStalk`).

## Main results

* `TauCeti.ValuationSpectrum.isContinuous_of_isContinuous_comap`: a valuation on `B` whose pullback
  to `A` is continuous is continuous.
* `TauCeti.ValuationSpectrum.mem_spa_integralClosure_iff`: `w ∈ Spa(B, B⁺)` iff its pullback lies
  in `Spa(A, A⁺)`.
* `AlgHom.comap_mem_spa_integralClosure`: an `A`-algebra map `B → C` of finite
  algebras pulls `Spa(C, C⁺)` back into `Spa(B, B⁺)`; in particular the `A`-algebra
  automorphisms of `B` act on `Spa(B, B⁺)`.
* `TauCeti.ValuationSpectrum.exists_mem_spa_supp_eq_comap_eq`: a point of `Spa(A, A⁺)` lifts to
  `Spa(B, B⁺)` with any prescribed support lying over its own.
* `TauCeti.Huber.Pair.Hom.range_spaComap_of_finite`: the image on adic spectra of a module-finite
  Huber-pair morphism with integral-closure plus ring is the preimage under `suppFun` of the image
  of `PrimeSpectrum.comap`.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale.exists_isIdempotentElem_range_spaComap` and
  `TauCeti.Huber.Pair.Hom.IsFiniteEtale.isClopen_range_spaComap`: the image on adic spectra of a
  finite étale morphism of Huber pairs over a Tate ring is cut out by an idempotent and is clopen.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale.surjective_spaComap`: a faithfully flat finite étale
  morphism of Huber pairs over a Tate ring is surjective on adic spectra.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale.surjective_spaComap_iff`: over a complete Hausdorff Tate
  ring, a finite étale morphism of Huber pairs is surjective on adic spectra if and only if it is
  faithfully flat.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale.finite_fibre`: the fibre of a finite étale morphism of
  Huber pairs over a point `x` is finite, of cardinality at most the rank of `B` at `supp x`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.4, Remark 2.4.2.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §7, Definition 7.1 and
  Lemma 7.3.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Definition 7.23.
-/

public section

open Filter Topology TauCeti.Huber

namespace TauCeti

namespace ValuationSpectrum

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [Algebra A B] [Module.Finite A B] [IsModuleTopology A B]
  {Aplus : Subring A}

/-- **Continuity of a valuation on a finite algebra over a Tate ring.** If `B` is a finite
`A`-algebra with its natural topology and the pullback of `w ∈ Spv B` to `A` is continuous, then
`w` is continuous. -/
theorem isContinuous_of_isContinuous_comap {w : Spv B}
    (hw : (comap (algebraMap A B) w).IsContinuous) : w.IsContinuous := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  set V := w.valuation
  set ι := algebraMap A B
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hιϖ : IsPseudoUniformizer (ι ϖ) := hϖ.map (continuous_algebraMap A B)
  have hϖ0 : V (ι ϖ) ≠ 0 := (hιϖ.isUnit.map V).ne_zero
  -- the pullback of `V` to `A` is continuous
  have hu : (V.comap ι).IsContinuous := by
    rw [isContinuous_def] at hw
    refine (Valuation.IsEquiv.isContinuous_iff fun x y ↦ ?_).mp hw
    rw [valuation_le_iff, comap_vle, ← valuation_le_iff, Valuation.comap_apply,
      Valuation.comap_apply]
  -- the integers `A⁺` of the pullback form an open subring of `A`
  set Aplus := (V.comap ι).integer
  have hAplus : IsOpen (Aplus : Set A) := by
    simpa [Aplus, Valuation.integer] using hu.isOpen_le (b := 1) (by simp)
  -- `V ≤ 1` on the open ring `B⁺`, the integral closure of the image of `A⁺`
  set Bplus := (integralClosure (Aplus.map ι) B).toSubring
  have hle : ∀ b ∈ Bplus, V b ≤ 1 := fun b hb ↦ by
    refine (Subring.integralClosure_subring_le_iff (T := V.integer)).mpr ?_ hb
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  have hBplus : IsOpen (Bplus : Set B) := isOpen_integralClosure_map_algebraMap hAplus
  -- a power of `ι ϖ` pushes every element into `B⁺`
  have habs (b : B) : ∃ m : ℕ, V (ι ϖ) ^ m * V b ≤ 1 := by
    obtain ⟨m, hm⟩ :=
      exists_mul_pow_mem_of_isTopologicallyNilpotent hιϖ.isTopologicallyNilpotent
        (hBplus.mem_nhds Bplus.zero_mem) b
    exact ⟨m, by simpa [mul_comm] using hle _ hm⟩
  -- each `{b | V b < V c}` contains a translate of the open set `ϖᴺ B⁺` around each of its points
  rw [isContinuous_def, Valuation.isContinuous_iff_forall_ne_zero]
  intro c hc
  obtain ⟨N, hN⟩ :=
    Valuation.exists_pow_lt_of_isIntegral hu hϖ.isTopologicallyNilpotent hϖ0 habs hc
  obtain ⟨u, hιu⟩ := hιϖ.isUnit
  refine isOpen_iff_mem_nhds.mpr fun b₀ hb₀ ↦ ?_
  have hmem : {x : B | ((u⁻¹ : Bˣ) : B) ^ N * (x - b₀) ∈ Bplus} ∈ 𝓝 b₀ :=
    (hBplus.preimage (by fun_prop)).mem_nhds (by simp [Bplus.zero_mem])
  filter_upwards [hmem] with x hx
  have hx' : V (x - b₀) ≤ V (ι ϖ) ^ N := by
    calc V (x - b₀) = V (ι ϖ) ^ N * V (((u⁻¹ : Bˣ) : B) ^ N * (x - b₀)) := by
          rw [← map_pow, ← map_mul, ← mul_assoc, ← hιu, ← mul_pow, Units.mul_inv, one_pow,
            one_mul]
      _ ≤ V (ι ϖ) ^ N * 1 := by gcongr; exact hle _ hx
      _ = V (ι ϖ) ^ N := mul_one _
  rw [← add_sub_cancel b₀ x]
  exact V.map_add_lt hb₀ (hx'.trans_lt hN)

/-- **The adic spectrum of a finite algebra is the preimage of the base.** For a finite
`A`-algebra `B` with its natural topology over a Tate ring and a subring `A⁺`, a point
`w ∈ Spv B` lies in `Spa(B, B⁺)`, with `B⁺` the integral closure of the image of `A⁺`, exactly when
its pullback lies in `Spa(A, A⁺)`. -/
theorem mem_spa_integralClosure_iff {w : Spv B} :
    w ∈ spa (integralClosure (Aplus.map (algebraMap A B)) B).toSubring ↔
      comap (algebraMap A B) w ∈ spa Aplus := by
  rw [spa_integralClosure]
  refine ⟨comap_mem_spa (continuous_algebraMap A B) fun a ha ↦ Subring.mem_map.mpr ⟨a, ha, rfl⟩,
    fun hw ↦ ?_⟩
  exact (mem_spa_map_iff (continuous_algebraMap A B) Aplus
    (isContinuous_of_isContinuous_comap ((mem_spa_iff _ _).mp hw).1)).mpr hw

/-- **Lifting points of the adic spectrum to a finite algebra.** Over a Tate ring with a subring
`A⁺`, a point `v ∈ Spa(A, A⁺)` is the pullback of a point of `Spa(B, B⁺)` with support any
prime `𝔮` of `B` lying over `supp v`, where `B` is a finite `A`-algebra with its natural topology
and `B⁺` the integral closure of the image of `A⁺`. -/
theorem exists_mem_spa_supp_eq_comap_eq {v : Spv A} (hv : v ∈ spa Aplus) (q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap A B) = v.supp) :
    ∃ w ∈ spa (integralClosure (Aplus.map (algebraMap A B)) B).toSubring,
      w.supp = q ∧ comap (algebraMap A B) w = v := by
  obtain ⟨w, hwq, hwv⟩ := exists_supp_eq_comap_eq (algebraMap A B) v q hq
  exact ⟨w, mem_spa_integralClosure_iff.mpr (hwv ▸ hv), hwq, hwv⟩

end ValuationSpectrum

namespace Huber.Pair.Hom

open ValuationSpectrum

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A}
  {T : Pair B}

/-- **The image on adic spectra of a module-finite Huber-pair morphism with integral-closure plus
ring.** Over a Tate ring `A`, if `φ : (A, A⁺) → (B, B⁺)` makes `B` a finite `A`-module with its
natural topology and `B⁺` is the integral closure of `φ(A⁺)`, then `Set.range φ.spaComap` consists
of the points `x ∈ Spa(A, A⁺)` whose support lies in
`Set.range (PrimeSpectrum.comap φ.toRingHom)`. -/
theorem range_spaComap_of_finite {φ : Hom S T} (hfin : φ.toRingHom.Finite)
    (hmod : letI := φ.toRingHom.toAlgebra; IsModuleTopology A B)
    (hplus : T.plus = (integralClosure (S.plus.map φ.toRingHom) B).toSubring) :
    Set.range φ.spaComap =
      {x : spa S.plus | suppFun x.val ∈ Set.range (PrimeSpectrum.comap φ.toRingHom)} := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : Module.Finite A B := hfin
  have : IsModuleTopology A B := hmod
  ext x; refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · exact ⟨suppFun y.val,
      by rw [← hy, spaComap_val]; exact (suppFun_comap φ.toRingHom y.val).symm⟩
  · obtain ⟨w, hw, -, hwx⟩ := exists_mem_spa_supp_eq_comap_eq x.property q.asIdeal
      (by rw [← suppFun_asIdeal]; exact congrArg PrimeSpectrum.asIdeal hq)
    exact ⟨⟨w, hplus ▸ hw⟩, Subtype.ext <| by rw [spaComap_val]; exact hwx⟩

/-- **A faithfully flat finite étale morphism of Huber pairs is surjective on adic spectra.** If
`φ : (A, A⁺) → (B, B⁺)` is finite étale over a Tate ring `A` and `B` is faithfully flat over `A`,
then `Spa(B, B⁺) → Spa(A, A⁺)` is surjective; `A` need not be complete. For finite algebras that
need not be étale or flat, `TauCeti.Huber.Pair.Hom.range_spaComap_of_finite` identifies the image
with the points whose support is contracted from a prime of `B`. -/
theorem IsFiniteEtale.surjective_spaComap {φ : Hom S T} (hφ : φ.IsFiniteEtale)
    (hff : φ.toRingHom.FaithfullyFlat) : Function.Surjective φ.spaComap := by
  rw [← Set.range_eq_univ, range_spaComap_of_finite hφ.finite hφ.isModuleTopology hφ.plus_eq,
    Set.eq_univ_iff_forall]
  exact fun x ↦ (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2 (suppFun x.val)

/-- **The image on adic spectra of a finite étale morphism is cut out by an idempotent.** For a
finite étale morphism `φ : (A, A⁺) → (B, B⁺)` over a Tate ring `A`, there is an idempotent `e : A`
such that `Set.range φ.spaComap` consists of the points `x ∈ Spa(A, A⁺)` with `e ∉ supp x`. -/
theorem IsFiniteEtale.exists_isIdempotentElem_range_spaComap {φ : Hom S T} (hφ : φ.IsFiniteEtale) :
    ∃ e : A, IsIdempotentElem e ∧ Set.range φ.spaComap = {x : spa S.plus | e ∉ x.val.supp} := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : Module.Finite A B := hφ.finite
  have : Algebra.Etale A B := hφ.etale
  have : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  obtain ⟨e, he, hsupp⟩ := Module.exists_isIdempotentElem_basicOpen_eq_support (R := A) B
  refine ⟨e, he, (range_spaComap_of_finite hφ.finite hφ.isModuleTopology hφ.plus_eq).trans
    (Set.ext fun x ↦ ?_)⟩
  have hx := Set.ext_iff.mp hsupp (suppFun x.val)
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, suppFun_asIdeal,
    ← Module.rankAtStalk_pos_iff_mem_support, PrimeSpectrum.rankAtStalk_pos_iff_mem_range_comap]
    at hx
  exact hx.symm

/-- **The image on adic spectra of a finite étale morphism over a Tate ring is clopen.** -/
theorem IsFiniteEtale.isClopen_range_spaComap {φ : Hom S T} (hφ : φ.IsFiniteEtale) :
    IsClopen (Set.range φ.spaComap) := by
  obtain ⟨e, he, hrange⟩ := hφ.exists_isIdempotentElem_range_spaComap
  have hpre : {x : spa S.plus | e ∉ x.val.supp} =
      (fun x : spa S.plus ↦ suppFun x.val) ⁻¹' (PrimeSpectrum.basicOpen e : Set _) := by ext; simp
  exact hrange ▸ hpre ▸ (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩).preimage
    (continuous_suppFun.comp continuous_subtypeVal)

section Complete

variable {A B : Type*} [CommRing A] [UniformSpace A] [T2Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A}
  {T : Pair B}

/-- **Surjectivity criterion for finite étale morphisms of Huber pairs.** A finite étale morphism
`φ : (A, A⁺) → (B, B⁺)` over a complete Hausdorff Tate ring `A` is surjective on adic spectra
exactly when `B` is faithfully flat over `A`. -/
theorem IsFiniteEtale.surjective_spaComap_iff {φ : Hom S T} (hφ : φ.IsFiniteEtale) :
    Function.Surjective φ.spaComap ↔ φ.toRingHom.FaithfullyFlat :=
  ⟨faithfullyFlat_of_surjective_spaComap
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hφ.etale).1, hφ.surjective_spaComap⟩

end Complete

end Huber.Pair.Hom

namespace Huber.Pair.Hom

open ValuationSpectrum

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A}
  {T : Pair B}

/-- **The fibres of a finite étale morphism of Huber pairs.** If `φ : (A, A⁺) → (B, B⁺)` is finite
étale, the points of `Spa(B, B⁺)` over a point `x` of `Spa(A, A⁺)` form a finite set with at most
`rank_x B` elements, the rank of the finite projective `A`-module `B` at the support of `x`. -/
theorem IsFiniteEtale.finite_fibre {φ : Hom S T} (hφ : φ.IsFiniteEtale) (x : spa S.plus) :
    (φ.spaComap ⁻¹' {x}).Finite ∧
      Nat.card (φ.spaComap ⁻¹' {x}) ≤
        letI := φ.toRingHom.toAlgebra; Module.rankAtStalk (R := A) B (suppFun x.val) := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite A B := hφ.finite
  have : Module.Flat A B := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hφ.etale).1
  -- the fibre of `Spa` embeds in the fibre of `Spv`
  let ι : φ.spaComap ⁻¹' {x} → ValuationSpectrum.comap (algebraMap A B) ⁻¹' {x.val} :=
    fun y ↦ ⟨y.val.val, (spaComap_val φ y).symm.trans (congrArg Subtype.val y.property)⟩
  have hι : Function.Injective ι := fun y y' h ↦ by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  have hfin := finite_preimage_comap_singleton (B := B) x.val
  have := hfin.to_subtype
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective ι hι), ?_⟩
  calc Nat.card (φ.spaComap ⁻¹' {x})
      ≤ Nat.card (ValuationSpectrum.comap (algebraMap A B) ⁻¹' {x.val}) :=
        Nat.card_le_card_of_injective ι hι
    _ ≤ Module.rankAtStalk (R := A) B (suppFun x.val) :=
      ncard_preimage_comap_singleton_le_rankAtStalk x.val

end Huber.Pair.Hom

end TauCeti

namespace AlgHom

open TauCeti TauCeti.ValuationSpectrum

variable {A B C : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [Algebra A B] [Module.Finite A B] [IsModuleTopology A B]
  [CommRing C] [TopologicalSpace C] [Algebra A C] [Module.Finite A C] [IsModuleTopology A C]
  {Aplus : Subring A}

/-- **`A`-algebra maps between finite algebras act on adic spectra.** If `B` and `C` are finite
`A`-algebras with their natural topologies over a Tate ring, an `A`-algebra map `σ : B → C` pulls
`Spa(C, C⁺)` back into `Spa(B, B⁺)`, where `B⁺` and `C⁺` are the integral closures of the image of
`A⁺`. -/
theorem comap_mem_spa_integralClosure (σ : B →ₐ[A] C) {w : Spv C}
    (hw : w ∈ spa (integralClosure (Aplus.map (algebraMap A C)) C).toSubring) :
    ValuationSpectrum.comap (σ : B →+* C) w ∈
      spa (integralClosure (Aplus.map (algebraMap A B)) B).toSubring := by
  rw [mem_spa_integralClosure_iff, ValuationSpectrum.comap_comap, σ.comp_algebraMap]
  exact mem_spa_integralClosure_iff.mp hw

end AlgHom
