/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ExactSequence
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Inflation
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Affine
import TauCeti.FieldTheory.Finite.Galois.ZHat

/-!
# Galois cohomology of connected groups over a finite field

Let `k` be a finite field and `G = Spec H` a geometrically connected affine group over `k`, not
necessarily of finite type. Then `H¹(k, G)` is trivial; more generally `H¹(Gal(M/k), G(M))` is
trivial for every Galois extension `M/k`.

Over a separably closed extension `Ω`, Lang's theorem writes the value of a cocycle `c` at the
Frobenius `φ` as `a⁻¹ φ(a)`. As `φ` topologically generates `Gal(Ω/k)`, the identity
`c σ = a⁻¹ σ(a)` then holds for all `σ`
(`TauCeti.NonabelianH1.Cocycle.eq_inv_mul_mul_smul_of_topologicalClosure_closure_eq_top`), so `c` is
a coboundary. An arbitrary Galois extension `M/k` embeds into an algebraic closure `Ω` of `k`, and
inflation from `M` to `Ω` is injective.

Consequently, let `1 → G'(M) → A → A'' → 1` be a short exact sequence of topological
`Gal(M/k)`-groups (`TauCeti.NonabelianH1.IsGroupExtension`): `G'(M)`, which is discrete, is
topologically embedded in `A`, and `A` has continuous multiplication and continuous Galois action.
If `G'` is geometrically connected, every Galois-fixed element of `A''` lifts to a Galois-fixed
element of `A`. When `A = G(M)` and `A'' = G''(M)` are the groups of points of affine groups over
`k`, whose fixed points are the rational points (`TauCeti.GaloisPoints.fixedPointsEquiv`), and the
sequence of `M`-points is exact (in particular `G(M) → G''(M)` is surjective, which is a hypothesis
here), this says that `G(k) → G''(k)` is surjective.

## Main results

* `TauCeti.geometricallyConnectedCommHopfAlgProperty.subsingleton_nonabelianH1_of_finite`:
  `H¹(Gal(M/k), G(M)) = 1` for every Galois extension `M/k`.
* `TauCeti.geometricallyConnectedCommHopfAlgProperty.subsingleton_galoisH1_of_finite`:
  `H¹(k, G) = 1`.
* `TauCeti.geometricallyConnectedCommHopfAlgProperty.exists_mem_fixedPoints_apply_eq_of_finite`:
  in a short exact sequence of topological `Gal(M/k)`-groups with kernel `G'(M)` topologically
  embedded, and with continuous multiplication and continuous Galois action on the middle term,
  every fixed element of the quotient lifts to a fixed element.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Corollary 17.98.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.2.3.
-/

public section

namespace TauCeti.geometricallyConnectedCommHopfAlgProperty

open GaloisPoints

universe u

variable {k : Type u} [Field k] [Finite k] {H : CommHopfAlgCat.{u} k}
  (hH : geometricallyConnectedCommHopfAlgProperty k H)

include hH

/-- The `H¹` of a geometrically connected affine group over a finite field `k` vanishes over a
separably closed Galois extension `Ω`. -/
private theorem subsingleton_nonabelianH1_of_isSepClosed (Ω : Type u) [Field Ω] [Algebra k Ω]
    [IsSepClosed Ω] [IsGalois k Ω] :
    Subsingleton (NonabelianH1 Gal(Ω/k) (GaloisPoints k H Ω)) := by
  have := Fintype.ofFinite k
  let φ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k Ω
  have hφ : (φ : Ω →ₐ[k] Ω) = _root_.FiniteField.frobeniusAlgHom k Ω := AlgHom.ext fun _ ↦ rfl
  refine subsingleton_of_forall_eq 1 fun c ↦ c.induction_on fun f ↦ ?_
  -- By Lang's theorem the value at `φ` is a coboundary `a⁻¹ * φ • a`.
  obtain ⟨x, hx⟩ := FiniteField.exists_inv_mul_frobeniusPoints_eq hH ((equiv k H Ω).symm (f φ))
  set a := equiv k H Ω x
  have hfφ : f φ = a⁻¹ * φ • a := (equiv k H Ω).symm.injective <| by
    rw [← hx, FiniteField.frobeniusPoints_eq_mapValue, pow_one, ← hφ, map_mul, map_inv,
      equiv_symm_smul]
    simp [a]
  -- Since `φ` topologically generates the Galois group, `f` is the coboundary of `a` everywhere.
  have hs : (Subgroup.closure {φ}).topologicalClosure = ⊤ := by
    rw [← Subgroup.zpowers_eq_closure]
    exact FiniteField.topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic k Ω
  refine NonabelianH1.mk_eq_one_iff.2 ⟨a, fun g ↦ ?_⟩
  simpa using NonabelianH1.Cocycle.eq_inv_mul_mul_smul_of_topologicalClosure_closure_eq_top hs
    (isClosed_setOfPred_smul_eq a) (f := 1) (f' := f) (by simpa using hfφ) g

/-- **The Galois cohomology of a connected group over a finite field is trivial.** Let `G = Spec H`
be a geometrically connected affine group over a finite field `k`. Then
`H¹(Gal(M/k), G(M))` is trivial for every Galois extension `M/k`, finite or infinite. -/
theorem subsingleton_nonabelianH1_of_finite (M : Type*) [Field M] [Algebra k M] [IsGalois k M] :
    Subsingleton (NonabelianH1 Gal(M/k) (GaloisPoints k H M)) := by
  -- Embed `M` into an algebraic closure `Ω` of `k`, which is Galois over `k` and over `M`.
  let Ω := AlgebraicClosure k
  have : IsGalois k Ω := ⟨⟩
  have := hH.subsingleton_nonabelianH1_of_isSepClosed Ω
  let τ : M →ₐ[k] Ω := IsAlgClosed.lift
  exact (infl_injective H τ).subsingleton

/-- **`H¹(k, G) = 1` for a connected group `G` over a finite field `k`.** For a geometrically
connected affine group `G = Spec H` over a finite field `k`, the Galois cohomology set `H¹(k, G)` is
trivial. -/
theorem subsingleton_galoisH1_of_finite : Subsingleton (GaloisH1 k H) :=
  hH.subsingleton_nonabelianH1_of_finite (SeparableClosure k)

/-- **Lifting rational points along an extension with connected kernel.** Let `M/k` be a Galois
extension of a finite field and let `1 → G'(M) → A → A'' → 1` be a short exact sequence of
topological `Gal(M/k)`-groups (`TauCeti.NonabelianH1.IsGroupExtension`), so that `G'(M)`, which is
discrete, is topologically embedded in `A`. Assume that `A` has continuous multiplication and
continuous Galois action, and that `G' = Spec H` is a geometrically connected affine group over
`k`. Then every `Gal(M/k)`-fixed element of `A''` is the image of a `Gal(M/k)`-fixed element of
`A`. -/
theorem exists_mem_fixedPoints_apply_eq_of_finite {M : Type*} [Field M] [Algebra k M]
    [IsGalois k M] {A A'' : Type*} [Group A] [TopologicalSpace A] [ContinuousMul A]
    [MulDistribMulAction Gal(M/k) A] [ContinuousSMul Gal(M/k) A] [Group A''] [TopologicalSpace A'']
    [MulDistribMulAction Gal(M/k) A''] {i : GaloisPoints k H M →ₜ* A} {p : A →ₜ* A''}
    (hE : NonabelianH1.IsGroupExtension Gal(M/k) i p) (c : FixedPoints.subgroup Gal(M/k) A'') :
    ∃ a ∈ FixedPoints.subgroup Gal(M/k) A, p a = c :=
  have := hH.subsingleton_nonabelianH1_of_finite M
  hE.connecting_eq_one_iff.1 (Subsingleton.elim _ _)

end TauCeti.geometricallyConnectedCommHopfAlgProperty
