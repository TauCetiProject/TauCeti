/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Supercommutativity
import Mathlib.GroupTheory.GroupAction.Ring
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Generators
import TauCeti.LinearAlgebra.Matrix.Triangular.Derivation

/-!
# Derivations of the signed symmetric algebra

For an internally graded module `V` over any Koszul-signed degree semiring `ι` (such as `ℤ` or
`ZMod 2`), a linear map `δ : V → A(V)` into the signed symmetric algebra
`A(V) = TauCeti.SignedSym G` which shifts degree by any `k : ι` extends uniquely to a linear
endomorphism `d` of `A(V)` satisfying the Koszul-signed Leibniz rule

`d (a * b) = d a * b + ((-1 : ℤˣ) ^ (k * p)) • (a * d b)` for `a` of degree `p`.

This extension `TauCeti.SignedSym.liftDerivation` again shifts degree by `k`. For Koszul-odd `k`
(`(-1 : ℤˣ) ^ k = -1`, covering cohomological degree `1 : ℤ`, homological degree `-1 : ℤ`, and
odd parity `1 : ZMod 2`) the sign is `(-1) ^ p` (`TauCeti.SignedSym.liftDerivation_mul_of_odd`),
and for Koszul-even `k` there is no sign. The square of an odd derivation is an unsigned
derivation, so it vanishes as soon as it vanishes on generators. When `ι = ℤ` and `k = 1`, `d` is
the differential of a differential graded algebra structure on `A(V)` exactly when `d (δ x) = 0`
for every `x : V`. This reduces the identity `d ∘ d = 0` for the differential of a free
supercommutative algebra, such as the contact homology differential in either integer or parity
grading, to a check on generators. The partial derivatives
(`TauCeti.SignedSym.pderiv` in `TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Contraction`) are
derivations of this kind of either parity.

The extension is constructed through the universal property of `A(V)` using the shared
lower-triangular `2 × 2` matrix construction in `TauCeti.LinearAlgebra.Matrix.Triangular.Derivation`
(`TauCeti.triangularDerivationMap`, `TauCeti.triangularDerivation`): the matrices
`[[a, 0], [d a, σ a]]`, where `σ` is the grade automorphism `a ↦ (-1) ^ (k * |a|) • a`, multiply
as `a + ε d a` in the dual numbers over `A(V)` with one generator `ε` of degree `k`. The signed
Leibniz rule for `d` is multiplicativity of `a ↦ [[a, 0], [d a, σ a]]`. Uniqueness, homogeneity,
and square-zero reduction instantiate
`TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Generators`.

## Main definitions

* `TauCeti.SignedSym.liftDerivation`: the derivation extending a degree-`k` assignment on
  generators for any degree `k : ι`.

## Main results

* `TauCeti.SignedSym.apply_map_eq_map_apply_of_leibniz`: a graded algebra map out of `A(V)`
  intertwines signed Leibniz maps as soon as it does so on generators.
* `TauCeti.SignedSym.liftDerivation_mul`: the Koszul-signed Leibniz rule, and
  `TauCeti.SignedSym.liftDerivation_mul_of_odd`: its form for Koszul-odd `k`.
* `TauCeti.SignedSym.isHomogeneous_liftDerivation`: the extension has degree `k`.
* `TauCeti.SignedSym.eq_liftDerivation` and `TauCeti.SignedSym.existsUnique_extension`:
  a derivation is determined by its values on generators.
* `TauCeti.SignedSym.comp_self_eq_zero_iff`: a Koszul-odd-degree signed Leibniz map squares to
  zero if and only if its square vanishes on generators.
* `TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff`: for integer gradings and degree `1`, the
  extension is a differential graded algebra differential if and only if it kills the image of the
  assignment.

## References

* J. Pardon, *Contact homology and virtual fundamental cycles*, equation (1.1), for the free
  supercommutative algebra on which the contact homology differential is defined.
-/

public section

namespace TauCeti.SignedSym

universe u v

variable {R : Type u} [CommRing R]
variable {V : Type v} [AddCommGroup V] [Module R V]

section General

variable {ι : Type*} [DecidableEq ι] [CommSemiring ι] [Module ι (Additive ℤˣ)]
variable {G : InternalGrading R V ι}

/-- A graded algebra map out of `A(V)` intertwines signed Leibniz maps if it does so on
all generators. Neither degree-shift nor square-zero hypotheses are needed. -/
theorem apply_map_eq_map_apply_of_leibniz {A : Type*} [Ring A] [Algebra R A]
    {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
    {dV : SignedSym G →ₗ[R] SignedSym G}
    (hV : ∀ {p : ι} {a : SignedSym G}, a ∈ signedSymPiece G p →
      ∀ b, dV (a * b) = dV a * b + ((-1 : ℤˣ) ^ p) • (a * dV b))
    {d : A →ₗ[R] A}
    (hd : ∀ {p : ι} {a : A}, a ∈ 𝒜 p →
      ∀ b, d (a * b) = d a * b + ((-1 : ℤˣ) ^ p) • (a * d b))
    (f : signedSymPiece G →ₐᵍ[R] 𝒜)
    (hgen : ∀ x, d (f (generator G x)) = f (dV (generator G x)))
    (a : SignedSym G) : d (f a) = f (dV a) :=
  apply_map_eq_map_apply_of_signedLeibniz_of_adjoin_eq_top
    (𝒜 := signedSymPiece G) (ℬ := 𝒜) hV hd f (fun ha ↦ Graded.map_mem f ha)
    (adjoin_range_generator G) (Set.forall_mem_range.2 hgen) a

section Lift

/-- The twisted generator assignment `x ↦ (-1) ^ (k * p) • generator G x` for `x` of degree
`p`. -/
private noncomputable def twistGenerator (G : InternalGrading R V ι) (k : ι) :
    V →ₗ[R] SignedSym G :=
  DirectSum.homogeneousExtend G.piece
    (fun p ↦ ((((-1 : ℤˣ) ^ (k * p)).val : R) • generator G) ∘ₗ (G.piece p).subtype)

private theorem twistGenerator_of_mem (k : ι) {p : ι} {x : V} (hx : x ∈ G.piece p) :
    twistGenerator G k x = ((-1 : ℤˣ) ^ (k * p)) • generator G x := by
  rw [twistGenerator, DirectSum.homogeneousExtend_of_mem G.piece _ hx]
  simp [Int.cast_smul_eq_zsmul, Units.smul_def]

/-- The grade automorphism `a ↦ (-1) ^ (k * |a|) • a` of `A(V)`. -/
private noncomputable def twist (G : InternalGrading R V ι) (k : ι) :
    SignedSym G →ₐ[R] SignedSym G :=
  lift G (twistGenerator G k) fun p q x y hx hy ↦ by
    rw [twistGenerator_of_mem k hx, twistGenerator_of_mem k hy, smul_mul_assoc, mul_smul_comm,
      generator_mul_generator G hx hy, mul_smul_comm, smul_mul_assoc]
    simp only [smul_smul]
    congr 1
    ac_rfl

private theorem twist_of_mem (k : ι) {p : ι} {a : SignedSym G} (ha : a ∈ signedSymPiece G p) :
    twist G k a = ((-1 : ℤˣ) ^ (k * p)) • a := by
  refine homogeneous_induction G (P := fun p a ↦ twist G k a = ((-1 : ℤˣ) ^ (k * p)) • a)
    (by simp)
    (fun p x hx ↦ by simp [twist, twistGenerator_of_mem k hx])
    (fun p q a b ha hb ↦ by
      rw [map_mul, ha, hb, smul_mul_assoc, mul_smul_comm, smul_smul, ← uzpow_add, mul_add,
        add_comm])
    (fun _ ↦ by simp [Units.smul_def])
    (fun _ a b ha hb ↦ by simp only [map_add, ha, hb, Units.smul_def, zsmul_add])
    (fun _ r a ha ↦ by rw [map_smul, ha, smul_comm])
    ha

variable {δ : V →ₗ[R] SignedSym G} {k : ι}
variable (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k)

variable (δ) in
/-- The derivation of `A(V)` extending a linear map `δ : V → A(V)` of degree `k`. It satisfies the
Koszul-signed Leibniz rule `TauCeti.SignedSym.liftDerivation_mul` with the sign `(-1) ^ (k * p)`,
has degree `k`, and is the unique such extension of `δ` (`TauCeti.SignedSym.eq_liftDerivation`). -/
noncomputable def liftDerivation : SignedSym G →ₗ[R] SignedSym G :=
  triangularDerivation <|
    lift G (triangularDerivationMap (generator G) (twist G k) δ) fun p q x y hx hy ↦ by
      have hgx := generator_mem_signedSymPiece G hx
      have hgy := generator_mem_signedSymPiece G hy
      refine triangularDerivationMap_mul_eq_smul_mul (generator G) (twist G k) δ
        (s₁ := (-1 : ℤˣ) ^ (k * p)) (s₂ := (-1 : ℤˣ) ^ (k * q))
        (generator_mul_generator G hx hy) ?_ ?_ (twist_of_mem k hgx) (twist_of_mem k hgy)
      · rw [← uzpow_add, ← add_mul]
        exact mul_eq_uzpow_smul_mul G (hδ.map_mem hx) hgy
      · rw [← uzpow_add, mul_comm k p, ← mul_add]
        exact mul_eq_uzpow_smul_mul G hgx (hδ.map_mem hy)

/-- The derivation extends the assignment on generators. -/
@[simp]
theorem liftDerivation_generator (x : V) : liftDerivation δ hδ (generator G x) = δ x := by
  simp [liftDerivation]

/-- **The Koszul-signed Leibniz rule**: for a left factor of degree `p`,
`d (a * b) = d a * b + (-1) ^ (k * p) • (a * d b)`. -/
theorem liftDerivation_mul {p : ι} {a : SignedSym G} (ha : a ∈ signedSymPiece G p)
    (b : SignedSym G) :
    liftDerivation δ hδ (a * b) =
      liftDerivation δ hδ a * b + ((-1 : ℤˣ) ^ (k * p)) • (a * liftDerivation δ hδ b) := by
  rw [liftDerivation, triangularDerivation_mul (twist G k) (adjoin_range_generator G)
    (by rintro _ ⟨x, rfl⟩; simp), twist_of_mem k ha, smul_mul_assoc]

/-- **The signed Leibniz rule of an odd derivation**: for Koszul-odd `k` and a left factor of
degree `p`, `d (a * b) = d a * b + (-1) ^ p • (a * d b)`. -/
theorem liftDerivation_mul_of_odd (hk : (-1 : ℤˣ) ^ k = -1) {p : ι} {a : SignedSym G}
    (ha : a ∈ signedSymPiece G p) (b : SignedSym G) :
    liftDerivation δ hδ (a * b) =
      liftDerivation δ hδ a * b + ((-1 : ℤˣ) ^ p) • (a * liftDerivation δ hδ b) := by
  rw [liftDerivation_mul hδ ha, uzpow_mul, hk]

/-- The derivation annihilates the unit. -/
@[simp]
theorem liftDerivation_one : liftDerivation δ hδ 1 = 0 :=
  map_one_eq_zero_of_leibniz (signedSymPiece G) (liftDerivation_mul hδ)

/-- The derivation annihilates the coefficients. -/
@[simp]
theorem liftDerivation_algebraMap (r : R) : liftDerivation δ hδ (algebraMap R _ r) = 0 :=
  map_algebraMap_of_leibniz (signedSymPiece G) (liftDerivation_mul hδ) r

/-- The derivation shifts degree by `k`. -/
theorem isHomogeneous_liftDerivation :
    LinearMap.IsHomogeneous (liftDerivation δ hδ) (signedSymPiece G) (signedSymPiece G) k := by
  have hcomp : liftDerivation δ hδ ∘ₗ generator G = δ :=
    LinearMap.ext (liftDerivation_generator hδ)
  exact isHomogeneous_of_signedLeibniz_of_adjoin_range_eq_top (𝒜 := signedSymPiece G)
    (liftDerivation_mul hδ) (adjoin_range_generator G) G.isInternal.submodule_iSup_eq_top
    (isHomogeneous_signedSymGenerator G) (by rwa [hcomp])

/-- **Uniqueness of derivations**: a linear endomorphism of `A(V)` satisfying the Koszul-signed
Leibniz rule of degree `k` and agreeing with `δ` on generators is `liftDerivation δ hδ`. No degree
condition on the endomorphism is needed. -/
theorem eq_liftDerivation {d : SignedSym G →ₗ[R] SignedSym G}
    (hleibniz : ∀ {p : ι} {a : SignedSym G}, a ∈ signedSymPiece G p → ∀ b : SignedSym G,
      d (a * b) = d a * b + ((-1 : ℤˣ) ^ (k * p)) • (a * d b))
    (hgen : ∀ x, d (generator G x) = δ x) : d = liftDerivation δ hδ :=
  eq_of_signedLeibniz_of_adjoin_eq_top (𝒜 := signedSymPiece G) hleibniz
    (liftDerivation_mul hδ) (adjoin_range_generator G)
    (Set.forall_mem_range.2 fun x => (hgen x).trans (liftDerivation_generator hδ x).symm)

end Lift

/-- **Derivations are free on generators**: a linear map `δ : V → A(V)` of degree `k` extends
uniquely to a linear endomorphism of `A(V)` satisfying the Koszul-signed Leibniz rule with the
sign `(-1) ^ (k * p)`. -/
theorem existsUnique_extension {δ : V →ₗ[R] SignedSym G} {k : ι}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) :
    ∃! d : SignedSym G →ₗ[R] SignedSym G, d ∘ₗ generator G = δ ∧
      ∀ {p : ι} {a : SignedSym G}, a ∈ signedSymPiece G p → ∀ b : SignedSym G,
        d (a * b) = d a * b + ((-1 : ℤˣ) ^ (k * p)) • (a * d b) :=
  ⟨liftDerivation δ hδ,
    ⟨LinearMap.ext (liftDerivation_generator hδ), liftDerivation_mul hδ⟩,
    fun _ hd => eq_liftDerivation hδ hd.2 fun x => LinearMap.congr_fun hd.1 x⟩

/-- **The square of an odd derivation is determined by generators**: a linear endomorphism of
`A(V)` of Koszul-odd degree `k` (`(-1 : ℤˣ) ^ k = -1`) satisfying the signed Leibniz rule squares
to zero if and only if its square vanishes on generators. The square is an unsigned derivation,
since the two cross terms of the signed Leibniz rule cancel. -/
theorem comp_self_eq_zero_iff {d : SignedSym G →ₗ[R] SignedSym G} {k : ι}
    (hdeg : LinearMap.IsHomogeneous d (signedSymPiece G) (signedSymPiece G) k)
    (hk : (-1 : ℤˣ) ^ k = -1)
    (hleibniz : ∀ {p : ι} {a : SignedSym G}, a ∈ signedSymPiece G p → ∀ b : SignedSym G,
      d (a * b) = d a * b + ((-1 : ℤˣ) ^ p) • (a * d b)) :
    d ∘ₗ d = 0 ↔ ∀ x, d (d (generator G x)) = 0 := by
  rw [comp_self_eq_zero_iff_of_signedLeibniz_of_adjoin_eq_top hdeg hleibniz
    (fun i => by rw [uzpow_add, hk, mul_neg, mul_one]) (adjoin_range_generator G),
    Set.forall_mem_range]

end General

section Int

variable {G : InternalGrading R V ℤ}

/-- **The extension is a differential**: for integer gradings, `liftDerivation δ hδ` of a
degree-`1` assignment `δ` makes `A(V)` a differential graded algebra if and only if it annihilates
`δ x` for every `x : V`. -/
theorem isDGAlgebra_liftDerivation_iff {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1) :
    IsDGAlgebra (signedSymPiece G) (liftDerivation δ hδ) ↔
      ∀ x, liftDerivation δ hδ (δ x) = 0 := by
  refine ⟨fun h x => by simpa using h.sq_zero (generator G x), fun h => ?_⟩
  have hsq := (comp_self_eq_zero_iff (isHomogeneous_liftDerivation hδ) (uzpow_one (-1))
    (liftDerivation_mul_of_odd hδ (uzpow_one (-1)))).2 (by simpa using h)
  exact
    { map_mem := fun ha => (isHomogeneous_liftDerivation hδ).map_mem ha
      sq_zero := fun a => LinearMap.congr_fun hsq a
      leibniz := fun ha b => liftDerivation_mul_of_odd hδ (uzpow_one (-1)) ha b }

end Int

end TauCeti.SignedSym
