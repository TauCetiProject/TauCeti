/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.HighestWeight.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.Algebra.Homology.Ext.Efface
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Length
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ext
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.OfObjOn

/-!
# Donkin's criterion for filtrations by standard objects

Let `Δ(λ)`, `∇(λ)` be the standard and costandard objects of a highest weight system, and let `M`
be an object of finite length with composition factors `L(ν)`. If `Ext²(Δ(λ), ∇(μ)) = 0` for all
`λ` and `μ`, then `M` has a finite filtration with factors `Δ(λ)` as soon as `Ext¹(M, ∇(μ)) = 0`
for all `μ` (`TauCeti.HighestWeightSystem.hasStandardFlag_of_ext_eq_zero`). If also
`Ext¹(Δ(λ), ∇(μ)) = 0`, this is an equivalence, and the kernel of an epimorphism between objects
with such filtrations has such a filtration.

The hypothesis on `Ext²` does not follow from the one on `Ext¹`. Consider representations of the
quiver with vertices `1`, `2` and arrows `1 → 2`, `2 → 1`, in which all paths of length two are
zero, and order the labels by `1 < 2`. Let `P(i)` and `I(i)` be the projective cover and the
injective envelope of `L(i)`. Then `Δ(1) = ∇(1) = L(1)`, `Δ(2) = P(2)` and `∇(2) = I(2)` form a
highest weight system with `Ext¹(Δ(λ), ∇(μ)) = 0` for all `λ` and `μ`. Here `Ext²(Δ(1), ∇(1))` is
one-dimensional. The module `P(1)` is projective, so `Ext¹(P(1), ∇(μ)) = 0`, but it has no
filtration with factors `Δ(λ)`: its composition factors are `L(1)` and `L(2)`, and `Δ(2)` has the
same composition factors, so `P(1)` would be isomorphic to `Δ(2) = P(2)`, which has another head.
This example is not formalized here.

The vanishing of `Ext²` follows from that of `Ext¹` if every epimorphism onto `Δ(λ)` is dominated
by one whose kernel has a filtration with factors `Δ(ν)`
(`TauCeti.HighestWeightSystem.ext_two_standard_eq_zero`).

## Main definitions

* `TauCeti.HighestWeightSystem.HasStandardFlag`: finite filtrations with factors `Δ(λ)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.4.16.
* A. Beilinson, V. Ginzburg, W. Soergel, *Koszul duality patterns in representation theory*,
  J. Amer. Math. Soc. 9 (1996), 473–527, §3.2.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace TauCeti.HighestWeightSystem

universe t

variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [PartialOrder Λ]
  (H : HighestWeightSystem C Λ) {S : Set Λ} {M N : C} {lam mu : Λ}

/-- The objects with a finite filtration whose factors are standard objects `Δ(λ)`. -/
abbrev HasStandardFlag : ObjectProperty C :=
  (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj H.standard).isoClosure

/-! ### Labels of filtered objects -/

/-- Only finitely many labels occur in an object of finite length. -/
private theorem exists_finite_labels (hM : H.HasLabelsIn S M) :
    ∃ T : Set Λ, T.Finite ∧ H.HasLabelsIn T M := by
  refine hM.induction_on (motive := fun Z => ∃ T : Set Λ, T.Finite ∧ H.HasLabelsIn T Z) ?_ ?_
  · exact fun hZ => ⟨∅, Set.finite_empty, ObjectProperty.prop_of_isZero _ hZ⟩
  · rintro R hR ⟨T, hT, ih⟩ ⟨_, ⟨nu⟩, ⟨e⟩⟩
    refine ⟨insert (nu : Λ) T, hT.insert _,
      (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂ hR
        (H.hasLabelsIn_mono (Set.subset_insert _ _) _ ih)
        (ObjectProperty.prop_of_iso _ e.symm (H.hasLabelsIn_simple (Set.mem_insert _ _)))⟩

/-- A nonzero map to an object with composition factors `L(ν)`, `ν ∈ S`, gives a nonzero map to
one of these `L(ν)`. -/
private theorem exists_hom_simple_ne_zero (hN : H.HasLabelsIn S N) {f : M ⟶ N} (hf : f ≠ 0) :
    ∃ nu ∈ S, ∃ g : M ⟶ H.simple nu, g ≠ 0 := by
  by_contra! h
  refine hf (hN.hom_eq_zero_of_tgt (fun Z hZ g => ?_) f)
  obtain ⟨nu, hnu, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff H.simple).mp hZ
  rw [← cancel_mono e.hom, zero_comp]
  exact h nu hnu _

/-- The standard object `Δ(λ)` has a finite filtration with factors `Δ(ν)`. -/
theorem hasStandardFlag_standard (lam : Λ) : H.HasStandardFlag (H.standard lam) :=
  ExactStructure.hasFiniteFlag.of_label _ H.standard lam

/-- An object with a finite filtration by standard objects has a finite filtration by simple objects
`L(ν)`. -/
theorem HasStandardFlag.hasLabelsIn (hM : H.HasStandardFlag M) : H.HasLabelsIn Set.univ M :=
  hM.of_factors fun _ => H.hasLabelsIn_mono (Set.subset_univ _) _ H.hasLabelsIn_standard

section Ext

variable [HasExt.{t} C]

/-! ### Donkin's criterion -/

/-- If `Ext¹(M, ∇(ν)) = 0` and `M` has no nonzero maps to `L(κ)` for `κ < ν`, then
`Ext¹(M, L(ν)) = 0`. -/
private theorem ext_simple_eq_zero {nu : Λ}
    (h : ∀ x : Ext.{t} M (H.costandard nu) 1, x = 0)
    (hlt : ∀ kap < nu, ∀ f : M ⟶ H.simple kap, f = 0) (x : Ext.{t} M (H.simple nu) 1) :
    x = 0 := by
  have hS : (ShortComplex.mk (H.socle nu) (cokernel.π _) (cokernel.condition _)).ShortExact :=
    cokernelSequence_shortExact _
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (h _) (zero_add 1)
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective y
  have hf : f = 0 := by
    by_contra hf
    obtain ⟨kap, hkap, g, hg⟩ := H.exists_hom_simple_ne_zero (H.hasFiniteFlag_cokernel_socle nu) hf
    exact hg (hlt kap hkap g)
  subst hf
  simp

/-- If `λ` is minimal among the labels `ν` with `Hom(M, L(ν)) ≠ 0`, and `Ext¹(M, ∇(ν)) = 0` for
all `ν`, then `M` has an epimorphism onto `Δ(λ)`. -/
private theorem exists_epi_standard (h : ∀ nu, ∀ x : Ext.{t} M (H.costandard nu) 1, x = 0)
    {p : M ⟶ H.simple lam} (hp : p ≠ 0) (hlt : ∀ nu < lam, ∀ f : M ⟶ H.simple nu, f = 0) :
    ∃ q : M ⟶ H.standard lam, Epi q := by
  have hrad (x : Ext.{t} M (kernel (H.head lam)) 1) : x = 0 := by
    refine ExactStructure.hasFiniteFlag.ext_eq_zero (P := ObjectProperty.singleton M)
      (ExactStructure.le_hasFiniteFlag _ _ _ ((ObjectProperty.singleton_iff M M).mpr rfl))
      (H.hasFiniteFlag_kernel_head lam) (fun X Y hX hY => ?_) x
    obtain rfl := (ObjectProperty.singleton_iff M X).mp hX
    obtain ⟨nu, hnu, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff H.simple).mp hY
    exact ext_eq_zero_of_iso_right e
      (H.ext_simple_eq_zero (h nu) fun kap hkap => hlt kap (hkap.trans hnu))
  have hS : (ShortComplex.mk (kernel.ι (H.head lam)) (H.head lam)
      (kernel.condition _)).ShortExact := kernelSequence_shortExact _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS (Ext.mk₀ p) (zero_add 1) (hrad _)
  obtain ⟨q, rfl⟩ := Ext.homEquiv₀.symm.surjective y
  have hq : q ≫ H.head lam = p :=
    Ext.homEquiv₀.symm.injective ((Ext.mk₀_comp_mk₀ _ _).symm.trans hy)
  have := epi_of_ne_zero_to_simple hp
  exact ⟨q, (H.isEssentialEpi_head lam).epi_of_epi_comp q (hq ▸ this)⟩

/-- **Donkin's criterion**: suppose that `Ext²(Δ(λ), ∇(μ)) = 0` for all `λ` and `μ`, and let `M`
have finite length with composition factors `L(ν)`. If `Ext¹(M, ∇(μ)) = 0` for all `μ`, then `M` has
a finite filtration with factors `Δ(λ)`.

The hypothesis on `Ext²` cannot be replaced by `Ext¹(Δ(λ), ∇(μ)) = 0`. See the counterexample at the
top of this file. -/
theorem hasStandardFlag_of_ext_eq_zero
    (h₂ : ∀ lam mu, ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 2, x = 0)
    (hM : H.HasLabelsIn S M) (h : ∀ mu, ∀ x : Ext.{t} M (H.costandard mu) 1, x = 0) :
    H.HasStandardFlag M := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (HasLabelsIn.length_ne_top H hM)
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases hM₀ : IsZero M
    · exact ObjectProperty.prop_of_isZero _ hM₀
    obtain ⟨T, hT, hMT⟩ := H.exists_finite_labels hM
    -- The labels `ν` with `Hom(M, L(ν)) ≠ 0` form a finite nonempty set.
    let U : Set Λ := {nu | ∃ f : M ⟶ H.simple nu, f ≠ 0}
    have hU : U.Finite := hT.subset fun nu ⟨f, hf⟩ =>
      H.mem_of_hom_costandard_ne_zero hMT (f := f ≫ H.socle nu)
        fun h' => hf ((cancel_mono _).mp (h'.trans zero_comp.symm))
    have hne : U.Nonempty := by
      obtain ⟨nu, -, hnu⟩ := H.exists_hom_simple_ne_zero hM (f := 𝟙 M)
        fun h' => hM₀ ((IsZero.iff_id_eq_zero M).mpr h')
      exact ⟨nu, hnu⟩
    obtain ⟨lam, ⟨p, hp⟩, hmin⟩ := hU.exists_minimal hne
    obtain ⟨q, hq⟩ := H.exists_epi_standard h hp fun nu hnu f => by
      by_contra hf
      exact hnu.not_ge (hmin ⟨f, hf⟩ hnu.le)
    -- The kernel of `M ⟶ Δ(λ)` is shorter and satisfies the same hypotheses.
    have hlen := length_eq_length_kernel_add q
    have hK := H.hasLabelsIn_of_mono hM (kernel.ι q)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (HasLabelsIn.length_ne_top H hK)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (HasLabelsIn.length_ne_top H H.hasLabelsIn_standard)
    have hd₀ : d ≠ 0 := by
      rintro rfl
      have := (length_eq_zero_iff.mp hd.symm).of_epi (H.head lam)
      exact Simple.not_isZero _ this
    rw [← hn, ← hm, ← hd] at hlen
    have hmn : m < n := by
      have : n = m + d := by exact_mod_cast hlen
      lia
    exact (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
      (ExactStructure.abelian_conflation_of_epi q)
      (ih m hmn hK (fun mu => (kernelSequence_shortExact q).ext_X₁_eq_zero (h mu) (h₂ lam mu)) hm)
      (H.hasStandardFlag_standard lam)

/-- `Extⁿ(M, N) = 0` if `M` has a filtration with factors `Δ(λ)` and `Extⁿ(Δ(λ), N) = 0` for all
`λ`. -/
theorem HasStandardFlag.ext_eq_zero {n : ℕ} (hM : H.HasStandardFlag M)
    (h : ∀ lam, ∀ x : Ext.{t} (H.standard lam) N n, x = 0) (x : Ext.{t} M N n) : x = 0 := by
  by_contra hx
  obtain ⟨_, ⟨_, ⟨lam⟩, ⟨e⟩⟩, y, hy⟩ := hM.exists_ext_ne_zero hx
  exact hy (ext_eq_zero_of_iso e (h lam) y)

/-- Suppose that `Ext¹(Δ(λ), ∇(μ)) = Ext²(Δ(λ), ∇(μ)) = 0` for all `λ` and `μ`. Then an
object `M` of finite length with composition factors `L(ν)` has a filtration with factors `Δ(λ)` if
and only if `Ext¹(M, ∇(μ)) = 0` for all `μ`. -/
theorem hasStandardFlag_iff_ext_eq_zero
    (h₁ : ∀ lam mu, ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 1, x = 0)
    (h₂ : ∀ lam mu, ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 2, x = 0)
    (hM : H.HasLabelsIn S M) :
    H.HasStandardFlag M ↔ ∀ mu, ∀ x : Ext.{t} M (H.costandard mu) 1, x = 0 :=
  ⟨fun h mu => HasStandardFlag.ext_eq_zero H h fun lam => h₁ lam mu,
    H.hasStandardFlag_of_ext_eq_zero h₂ hM⟩

/-- **The kernel of an epimorphism between objects with filtrations by standard objects has such a
filtration**, if `Ext¹(Δ(λ), ∇(μ)) = Ext²(Δ(λ), ∇(μ)) = 0` for all `λ` and `μ`. -/
theorem HasStandardFlag.kernel
    (h₁ : ∀ lam mu, ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 1, x = 0)
    (h₂ : ∀ lam mu, ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 2, x = 0)
    (hM : H.HasStandardFlag M) (hN : H.HasStandardFlag N) (q : M ⟶ N) [Epi q] :
    H.HasStandardFlag (kernel q) :=
  H.hasStandardFlag_of_ext_eq_zero h₂
    (H.hasLabelsIn_of_mono (HasStandardFlag.hasLabelsIn H hM) (kernel.ι q))
    fun mu => (kernelSequence_shortExact q).ext_X₁_eq_zero
      (HasStandardFlag.ext_eq_zero H hM fun lam => h₁ lam mu)
      (HasStandardFlag.ext_eq_zero H hN fun lam => h₂ lam mu)

/-! ### A criterion for the vanishing of second extensions -/

/-- `Ext²(Δ(λ), N) = 0` if `Ext¹(Δ(ν), N) = 0` for all `ν`, and every epimorphism `p : E ⟶ Δ(λ)`
is dominated by an epimorphism `q ≫ p : P ⟶ Δ(λ)` whose kernel has a filtration by standard
objects. -/
theorem ext_two_standard_eq_zero (h₁ : ∀ nu, ∀ x : Ext.{t} (H.standard nu) N 1, x = 0)
    (hP : ∀ (E : C) (p : E ⟶ H.standard lam) [Epi p], ∃ (P : C) (q : P ⟶ E),
      Epi (q ≫ p) ∧ H.HasStandardFlag (Limits.kernel (q ≫ p)))
    (x : Ext.{t} (H.standard lam) N 2) : x = 0 := by
  obtain ⟨E, p, _, hx⟩ := Ext.exists_epi_mk₀_comp_eq_zero x
  obtain ⟨P, q, _, hK⟩ := hP E p
  have hS : (ShortComplex.mk (kernel.ι (q ≫ p)) (q ≫ p) (kernel.condition _)).ShortExact :=
    kernelSequence_shortExact _
  have hx' : (Ext.mk₀ (q ≫ p)).comp x (zero_add 2) = 0 := by
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hx, Ext.comp_zero]
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ x hx' one_add_one_eq_two
  rw [HasStandardFlag.ext_eq_zero H hK h₁ y, Ext.comp_zero]

end Ext

end TauCeti.HighestWeightSystem
