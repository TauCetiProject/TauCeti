/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Matching.Basic
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.NumberTheory.Quaternion.Ramification.Classification
import TauCeti.NumberTheory.Quaternion.Ramification.Embedding
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Matching conjugacy classes over a number field

Let `D = ℍ[F,a,b]` be a quaternion algebra over a number field `F`. An element of `GL₂(F)` with
separable characteristic polynomial `p` matches an element of `Dˣ` if and only if `p` is irreducible
over the completion `F_v` at every place `v` at which `D` is ramified. So if `D` is a division
algebra, matching is a bijection from the noncentral conjugacy classes of `Dˣ` to the elliptic
conjugacy classes of `GL₂(F)` which stay elliptic at all the ramified places.

The elliptic terms of the trace formulas of `Dˣ` and of `GL₂` are sums over these two sets of
classes. If the terms at matching classes agree, and if the term of `GL₂` is zero at every elliptic
class which is not elliptic at some ramified place, then the two sums agree. For functions which
match at every place the second condition holds, as the local orbital integrals on `GL₂(F_v)` vanish
at the hyperbolic elements if `D` is ramified at `v`.

## Main definitions

* `TauCeti.QuaternionAlgebra.locallyEllipticConjClasses a b`: the set of elliptic conjugacy classes
  of `GL₂(F)` which are elliptic at every place at which `ℍ[F,a,b]` is ramified.

## Main results

* `TauCeti.QuaternionAlgebra.exists_isMatching_iff_forall_irreducible`: the local–global principle
  for matching.
* `TauCeti.QuaternionAlgebra.bijOn_matchingClass_locallyEllipticConjClasses`: the bijection between
  conjugacy classes.
* `TauCeti.QuaternionAlgebra.hasSum_ellipticConjClasses_iff`: the comparison of sums over the
  noncentral classes of `Dˣ` and over the elliptic classes of `GL₂(F)`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Proposition 14.6.7.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.InfinitePlace Polynomial

open _root_.QuaternionAlgebra

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

/-- If `x` matches `M`, and the quaternion algebra is a division algebra over the extension `E`,
then the characteristic polynomial of `M` is irreducible over `E` as soon as it is separable. -/
private theorem irreducible_map_charpoly {F E : Type*} [Field F] [Field E] {c₁ c₂ c₃ : F}
    {d₁ d₂ d₃ : E} [IsDomain ℍ[E,d₁,d₂,d₃]] {x : ℍ[F,c₁,c₂,c₃]} {M : Matrix (Fin 2) (Fin 2) F}
    (h : IsMatching x M) (hM : M.charpoly.Separable) (f : F →+* E) (h₁ : f c₁ = d₁)
    (h₂ : f c₂ = d₂) (h₃ : f c₃ = d₃) : Irreducible (M.charpoly.map f) := by
  rw [← charpoly_map]
  exact (h.map f h₁ h₂ h₃).irreducible_charpoly_of_separable (charpoly_map M f ▸ hM.map)

variable {F : Type*} [Field F] [NumberField F] (a b : Fˣ)

/-- **The local–global principle for matching.** Let `M` be a `2 × 2` matrix over a number field `F`
with separable characteristic polynomial. Some element of `ℍ[F,a,b]` matches `M` if and only if the
characteristic polynomial of `M` is irreducible over the completion of `F` at every finite and every
real place at which `ℍ[F,a,b]` is ramified. -/
theorem exists_isMatching_iff_forall_irreducible {M : Matrix (Fin 2) (Fin 2) F}
    (hM : M.charpoly.Separable) :
    (∃ x : ℍ[F,(a : F),(b : F)], IsMatching x M) ↔
      (∀ v : HeightOneSpectrum (𝓞 F), IsRamifiedAt a b v →
        Irreducible (M.charpoly.map (algebraMap F (v.adicCompletion F)))) ∧
      ∀ w : {w : InfinitePlace F // w.IsReal}, IsRamifiedAtReal a b w →
        Irreducible (M.charpoly.map (embedding_of_isReal w.property)) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · have := (isDomain_iff_anisotropic_normForm _ _ _).2 <|
        (anisotropic_normForm_iff _ _ _).2 (isRamifiedAt_iff_forall_isUnit.1 hv)
      exact irreducible_map_charpoly hx hM _ rfl (map_zero _) rfl
    · have := (isDomain_iff_anisotropic_normForm _ _ _).2 <|
        (anisotropic_normForm_iff _ _ _).2 (isRamifiedAtReal_iff_forall_isUnit.1 hw)
      exact irreducible_map_charpoly hx hM _ rfl (map_zero _) rfl
  rintro ⟨hfin, hreal⟩
  by_cases hirr : Irreducible M.charpoly
  · -- the quadratic field `F[X]/(charpoly M)` embeds in `ℍ[F,a,b]`
    have hrank : Module.finrank F (AdjoinRoot M.charpoly) = 2 := by
      rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        charpoly_natDegree_eq_dim, Fintype.card_fin]
    have : Fact (Irreducible M.charpoly) := ⟨hirr⟩
    rw [exists_isMatching_iff_nonempty_algHom hirr,
      nonempty_algHom_iff_forall_isField_tensorProduct hrank]
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · exact (AdjoinRoot.algebraTensorAlgEquiv _ _).toMulEquiv.isField
        (AdjoinRoot.isField_iff_irreducible.2 (hfin v hv))
    · let := (embedding_of_isReal w.property).toAlgebra
      exact (AdjoinRoot.algebraTensorAlgEquiv _ _).toMulEquiv.isField
        (AdjoinRoot.isField_iff_irreducible.2 (hreal w hw))
  · -- `ℍ[F,a,b]` is not ramified anywhere, so it is a matrix algebra
    obtain ⟨e⟩ := nonempty_algEquiv_matrix_iff_forall_not_isRamifiedAt.2
      ⟨fun v hv ↦ hirr (Monic.irreducible_of_irreducible_map _ _ M.charpoly_monic (hfin v hv)),
        fun w hw ↦ hirr (Monic.irreducible_of_irreducible_map _ _ M.charpoly_monic (hreal w hw))⟩
    exact ⟨e.symm M, by simpa using isMatching_algEquiv_matrix e (e.symm M)⟩

/-- The set of elliptic conjugacy classes of `GL₂(F)`, for a number field `F`, which are
**elliptic at every ramified place** of `ℍ[F,a,b]`: the characteristic polynomial of an element is
irreducible over `F`, and over the completion of `F` at every finite and every real place at which
`ℍ[F,a,b]` is ramified. -/
def locallyEllipticConjClasses : Set (ConjClasses (GL (Fin 2) F)) :=
  {c ∈ ellipticConjClasses F |
    (∀ v : HeightOneSpectrum (𝓞 F), IsRamifiedAt a b v →
      c.map (GeneralLinearGroup.map (algebraMap F (v.adicCompletion F))) ∈
        ellipticConjClasses (v.adicCompletion F)) ∧
    ∀ w : {w : InfinitePlace F // w.IsReal}, IsRamifiedAtReal a b w →
      c.map (GeneralLinearGroup.map (embedding_of_isReal w.property)) ∈ ellipticConjClasses ℝ}

variable {a b}

theorem mem_locallyEllipticConjClasses_iff {c : ConjClasses (GL (Fin 2) F)} :
    c ∈ locallyEllipticConjClasses a b ↔ c ∈ ellipticConjClasses F ∧
      (∀ v : HeightOneSpectrum (𝓞 F), IsRamifiedAt a b v →
        c.map (GeneralLinearGroup.map (algebraMap F (v.adicCompletion F))) ∈
          ellipticConjClasses (v.adicCompletion F)) ∧
      ∀ w : {w : InfinitePlace F // w.IsReal}, IsRamifiedAtReal a b w →
        c.map (GeneralLinearGroup.map (embedding_of_isReal w.property)) ∈ ellipticConjClasses ℝ :=
  .rfl

/-- The class of `g` is elliptic at every ramified place exactly when the characteristic polynomial
of `g` is irreducible over `F` and over the completion at every ramified place. -/
@[simp]
theorem mk_mem_locallyEllipticConjClasses_iff {g : GL (Fin 2) F} :
    ConjClasses.mk g ∈ locallyEllipticConjClasses a b ↔
      Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly ∧
      (∀ v : HeightOneSpectrum (𝓞 F), IsRamifiedAt a b v →
        Irreducible ((g : Matrix (Fin 2) (Fin 2) F).charpoly.map
          (algebraMap F (v.adicCompletion F)))) ∧
      ∀ w : {w : InfinitePlace F // w.IsReal}, IsRamifiedAtReal a b w →
        Irreducible ((g : Matrix (Fin 2) (Fin 2) F).charpoly.map
          (embedding_of_isReal w.property)) := by
  simp [mem_locallyEllipticConjClasses_iff, ← charpoly_map]

theorem locallyEllipticConjClasses_subset :
    locallyEllipticConjClasses a b ⊆ ellipticConjClasses F :=
  Set.sep_subset _ _

/-- The set of classes which are elliptic at every ramified place depends only on the isomorphism
class of the quaternion algebra. -/
theorem locallyEllipticConjClasses_eq_of_nonempty_algEquiv {c d : Fˣ}
    (h : Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] ℍ[F,(c : F),(d : F)])) :
    locallyEllipticConjClasses a b = locallyEllipticConjClasses c d := by
  simp only [locallyEllipticConjClasses, isRamifiedAt_iff_of_nonempty_algEquiv h,
    isRamifiedAtReal_iff_of_nonempty_algEquiv h]

/-- An elliptic class of `GL₂(F)` is elliptic at every ramified place of `ℍ[F,a,b]` exactly when it
is the class matching some conjugacy class of `ℍ[F,a,b]ˣ`. -/
theorem mem_locallyEllipticConjClasses_iff_mem_range {c : ConjClasses (GL (Fin 2) F)}
    (hc : c ∈ ellipticConjClasses F) :
    c ∈ locallyEllipticConjClasses a b ↔ c ∈ Set.range (matchingClass (a : F) 0 (b : F)) := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  rw [mk_mem_ellipticConjClasses_iff] at hc
  rw [mk_mem_locallyEllipticConjClasses_iff, and_iff_right hc,
    mk_mem_range_matchingClass_iff
      (notMem_range_scalar_of_irreducible_charpoly hc),
    exists_isMatching_iff_forall_irreducible a b hc.separable]

variable (a b)

/-- **The bijection between conjugacy classes over a number field.** If `D = ℍ[F,a,b]` is a division
algebra, matching is a bijection from the noncentral conjugacy classes of `Dˣ` to the elliptic
conjugacy classes of `GL₂(F)` which are elliptic at every place at which `D` is ramified. -/
theorem bijOn_matchingClass_locallyEllipticConjClasses [IsDomain ℍ[F,(a : F),(b : F)]] :
    Set.BijOn (matchingClass (a : F) 0 (b : F)) (ConjClasses.noncenter ℍ[F,(a : F),(b : F)]ˣ)
      (locallyEllipticConjClasses a b) := by
  refine ⟨fun c hc ↦ ?_, matchingClass_injective.injOn, fun c hc ↦ ?_⟩
  · exact (mem_locallyEllipticConjClasses_iff_mem_range
      (matchingClass_mem_ellipticConjClasses_iff.2 hc)).2 ⟨c, rfl⟩
  · have hell := locallyEllipticConjClasses_subset hc
    obtain ⟨d, rfl⟩ := (mem_locallyEllipticConjClasses_iff_mem_range hell).1 hc
    exact ⟨d, matchingClass_mem_ellipticConjClasses_iff.1 hell, rfl⟩

/-- **The comparison of the elliptic terms.** Let `D = ℍ[F,a,b]` be a division algebra over a number
field `F`. Let `s` and `t` be functions on the conjugacy classes of `Dˣ` and of `GL₂(F)` which agree
at matching noncentral classes, and let `t` vanish at every elliptic class which is not elliptic at
some ramified place of `D`. Then the sum of `s` over the noncentral classes of `Dˣ` is the sum of
`t` over the elliptic classes of `GL₂(F)`. -/
theorem hasSum_ellipticConjClasses_iff [IsDomain ℍ[F,(a : F),(b : F)]] {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] {s : ConjClasses ℍ[F,(a : F),(b : F)]ˣ → E}
    {t : ConjClasses (GL (Fin 2) F) → E}
    (hst : ∀ c ∈ ConjClasses.noncenter ℍ[F,(a : F),(b : F)]ˣ, t (matchingClass _ _ _ c) = s c)
    (ht : ∀ c ∈ ellipticConjClasses F, c ∉ locallyEllipticConjClasses a b → t c = 0) {x : E} :
    HasSum (fun c : ellipticConjClasses F ↦ t c) x ↔
      HasSum (fun c : ConjClasses.noncenter ℍ[F,(a : F),(b : F)]ˣ ↦ s c) x := by
  let e := (bijOn_matchingClass_locallyEllipticConjClasses a b).equiv
  let i := Set.inclusion (locallyEllipticConjClasses_subset (a := a) (b := b))
  have hi : Function.Injective (i ∘ e) := (Set.inclusion_injective _).comp e.injective
  rw [← hi.hasSum_iff]
  · exact iff_of_eq (congrArg (HasSum · x) (funext fun c ↦ hst c c.property))
  · intro c hc
    refine ht c c.property fun hc' ↦ hc ⟨e.symm ⟨c, hc'⟩, ?_⟩
    simp [i]

end TauCeti.QuaternionAlgebra
