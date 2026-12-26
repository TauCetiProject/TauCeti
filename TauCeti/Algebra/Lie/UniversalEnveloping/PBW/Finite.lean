/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Ordered
public import TauCeti.Data.List.MonomialWord
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.LinearAlgebra.Multilinear.Span
import TauCeti.RingTheory.Adjoin.Polynomial.Basic

/-!
# Finite images of enveloping algebras from monic relations

If the images of a finite spanning family of a Lie algebra satisfy monic polynomial relations
over central scalars, every surjective image of its enveloping algebra is module-finite over
those scalars. The target algebra need not be commutative. Ordered PBW monomials group the
powers of each generator together. Reducing each power by its monic relation and using
multilinearity expresses every such product in terms of the bounded products.

This provides the finiteness argument both for enveloping algebras over central subalgebras and
for two-sided quotients by noncentral monic relations.

## References

* N. Jacobson, *Lie Algebras*, Chapter V (PBW).
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Appendix E, §E.2.
-/

public section

universe u v w x

namespace TauCeti.UniversalEnvelopingAlgebra

variable (R : Type u) (L : Type v)
variable [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

section PowerProducts

variable {A : Type x} [Semiring A] [Algebra R A]

/-- The ordered PBW monomial of the ordered monomial word of `c` is the ordered product
`X₁^{c₁} ⋯ X_n^{c_n}` of generator powers. -/
theorem pbwMonomial_monomialWord {n : ℕ} (e : Fin n → L) (c : Fin n → ℕ) :
    pbwMonomial R L e (monomialWord c) =
      ((List.finRange n).map fun i ↦
        _root_.UniversalEnvelopingAlgebra.ι R (e i) ^ c i).prod := by
  rw [monomialWord_def]
  induction List.finRange n with
  | nil => simp
  | cons i l ih =>
      rw [List.flatMap_cons, pbwMonomial_append, List.map_cons, List.prod_cons, ih]
      simp [pbwMonomial_def]

/-- Ordered products of generator powers span every surjective image of an enveloping algebra.
Only a spanning family of the Lie algebra and a compatible scalar action on the target are
required; the scalars `S` need not be commutative or act by central multiplication. -/
theorem span_range_orderedPowerProducts_eq_top (S : Type w) [Semiring S] [Module S A] [SMul R S]
    [IsScalarTower R S A] {n : ℕ} (e : Fin n → L)
    (he : Submodule.span R (Set.range e) = ⊤) (q : U →ₐ[R] A)
    (hq : Function.Surjective q) :
    Submodule.span S (Set.range fun c : Fin n → ℕ ↦
      ((List.finRange n).map fun i ↦ q (_root_.UniversalEnvelopingAlgebra.ι R (e i)) ^ c i).prod)
      = ⊤ := by
  let M := Submodule.span S (Set.range fun c : Fin n → ℕ ↦
    ((List.finRange n).map fun i ↦ q (_root_.UniversalEnvelopingAlgebra.ι R (e i)) ^ c i).prod)
  have hle : Submodule.span R (⋃ k, orderedPBWMonomials R L e k) ≤
      (M.restrictScalars R).comap q.toLinearMap := by
    rw [Submodule.span_le]
    intro a ha
    obtain ⟨k, hak⟩ := Set.mem_iUnion.mp ha
    obtain ⟨word, hword, -, rfl⟩ := (mem_orderedPBWMonomials_iff R L e).mp hak
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.coe_toLinearMap,
      Submodule.restrictScalars_mem, ← monomialWord_count hword,
      pbwMonomial_monomialWord, map_list_prod]
    simp only [List.map_map, Function.comp_def, map_pow]
    exact Submodule.subset_span ⟨_, rfl⟩
  rw [span_iUnion_orderedPBWMonomials_eq_top R L e he] at hle
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨a, rfl⟩ := hq x
  exact hle Submodule.mem_top

variable (S : Type w) [CommRing S] [SMul R S] [Algebra S A] [IsScalarTower R S A]

/-- If the generator images satisfy monic relations `p i`, the ordered products with exponent
of generator `i` strictly less than `(p i).natDegree` span the target. This is an explicit finite
spanning family even when the target is noncommutative. -/
theorem span_range_bounded_orderedPowerProducts_eq_top {n : ℕ} (e : Fin n → L)
    (he : Submodule.span R (Set.range e) = ⊤) (q : U →ₐ[R] A)
    (hq : Function.Surjective q) (p : Fin n → Polynomial S)
    (hp : ∀ i, (p i).Monic)
    (hpx : ∀ i, Polynomial.aeval (q (_root_.UniversalEnvelopingAlgebra.ι R (e i))) (p i) = 0) :
    Submodule.span S (Set.range fun c : ∀ i, Fin ((p i).natDegree) ↦
      ((List.finRange n).map fun i ↦
        q (_root_.UniversalEnvelopingAlgebra.ι R (e i)) ^ (c i : ℕ)).prod) = ⊤ := by
  apply top_unique
  rw [← span_range_orderedPowerProducts_eq_top R L S e he q hq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  classical
  let x (i : Fin n) := q (_root_.UniversalEnvelopingAlgebra.ι R (e i))
  let s (i : Fin n) : Set A := Set.range fun b : Fin (p i).natDegree ↦ x i ^ b.val
  let product := MultilinearMap.mkPiAlgebraFin S n A
  have hx (i : Fin n) : x i ^ c i ∈ Submodule.span S (s i) := by
    simpa only [s, x, Polynomial.aeval_X_pow] using
      (hp i).aeval_mem_span_pow (hpx i) (Polynomial.X ^ c i)
  have hset : product '' Set.univ.pi s ⊆ Set.range (fun b : ∀ i, Fin (p i).natDegree ↦
      ((List.finRange n).map fun i ↦ x i ^ (b i).val).prod) := by
    rintro _ ⟨z, hz, rfl⟩
    choose b hb using fun i ↦ hz i (Set.mem_univ i)
    exact ⟨b, by simp only [product, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map, hb]⟩
  simpa only [product, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map, SetLike.mem_coe] using
    Submodule.span_mono hset (product.map_mem_span_image_pi s hx)

end PowerProducts

section ModuleFinite

variable {A : Type x} [Ring A] [Algebra R A]
variable (S : Type w) [CommRing S] [SMul R S] [Algebra S A] [IsScalarTower R S A]

/-- A surjective image of an enveloping algebra is module-finite over central scalars `S`
if the images of a finite spanning family of the Lie algebra are integral over `S`.
The target algebra may be noncommutative. -/
theorem moduleFinite_of_isIntegral_of_span_eq_top {n : ℕ} (e : Fin n → L)
    (he : Submodule.span R (Set.range e) = ⊤) (q : U →ₐ[R] A)
    (hq : Function.Surjective q)
    (h : ∀ i, IsIntegral S (q (_root_.UniversalEnvelopingAlgebra.ι R (e i)))) :
    Module.Finite S A := by
  classical
  choose p hp hpx using h
  have hpx' : ∀ i, Polynomial.aeval (q (_root_.UniversalEnvelopingAlgebra.ι R (e i))) (p i) = 0 :=
    fun i ↦ by simpa only [Polynomial.aeval_def] using hpx i
  exact Module.finite_def.mpr (Submodule.fg_def.mpr
    ⟨_, Set.finite_range _, span_range_bounded_orderedPowerProducts_eq_top R L S e he q hq
      p hp hpx'⟩)

end ModuleFinite

end TauCeti.UniversalEnvelopingAlgebra
