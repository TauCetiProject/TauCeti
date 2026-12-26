/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
public import TauCeti.LinearAlgebra.BilinearMap.Gram.CrossDiscriminant
public import TauCeti.RingTheory.Discriminant.Regular
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.LinearAlgebra.Trace.QuasiInverse
import TauCeti.RingTheory.Discriminant.Peirce

/-!
# Hom cross-discriminants and the discriminant of `End (A × B)`

For abelian varieties `A` and `B`, composition pairs `Hom(B, A)` with `Hom(A, B)` into `End A`.
Taking the regular trace, the trace over `ℤ` of left multiplication on the whole of `End A`, gives
the **composition trace pairing** `(u, v) ↦ tr (u ∘ v)` (`AbelianVariety.compTracePairing`). The
cross-discriminant of this pairing on `ℤ`-bases of the two homomorphism groups, the square of the
determinant of the pairing matrix (`LinearMap.crossDiscr`), is the invariant
`c(Hom(B, A), Hom(A, B))` of Masser and Wüstholz. Since it is a square, it does not depend on the
bases (`LinearMap.crossDiscr_eq_crossDiscr`).

An endomorphism of `A × B` is a matrix `[[a, u], [v, d]]` with `a ∈ End A`, `d ∈ End B`,
`u : B ⟶ A` and `v : A ⟶ B` (`AbelianVariety.prod.endLinearEquiv`), and composition is matrix
multiplication (`AbelianVariety.prod.endLinearEquiv_mul`). When `A` and `B` are isogenous, the
regular trace of `End (A × B)` restricts on the block `End A` to twice the regular trace of
`End A`: left multiplication by `a` acts on the blocks `End A` and `Hom(B, A)`, and composing with
an isogeny and a quasi-inverse of it, whose composites are multiplication by its degree, shows
that it has the same trace on both. With the regular discriminant of a family adapted to the
idempotents of the two factors (`Algebra.regularDiscr_peirce`), this computes the discriminant of
`End (A × B)` in terms of those of `End A` and `End B` and the cross-discriminant.

The homomorphism groups of abelian varieties are finitely generated free `ℤ`-modules; this is not
yet available, so the results take bases of them, or assume `End A` finitely generated; for
isogenous `A` and `B` the other homomorphism groups are then finitely generated too, and freeness
follows from torsion-freeness.

## Main definitions

* `AbelianVariety.compEnd A B`: the composition `Hom(B, A) × Hom(A, B) → End A` as a bilinear map.
* `AbelianVariety.compTracePairing A B`: the composition trace pairing.
* `AbelianVariety.prod.endLinearEquiv A B`: the block decomposition
  `End (A × B) ≃ (End A × End B) × (Hom(B, A) × Hom(A, B))`.

## Main results

* `AbelianVariety.prod.endLinearEquiv_mul`: composition in `End (A × B)` is block matrix
  multiplication.
* `AbelianVariety.regularDiscr_end_prod`: for isogenous `A` and `B` with `End A` of rank `m`, the
  regular discriminant of `End (A × B)` is
  `(-1) ^ m * 2 ^ (4 * m) * c(Hom(B, A), Hom(A, B)) * disc (End A) * disc (End B)`.
* `AbelianVariety.compTracePairing_flip` and `AbelianVariety.crossDiscr_compTracePairing_comm`:
  for isogenous `A` and `B`, the trace of `v ∘ u` in `End B` is the trace of `u ∘ v` in `End A`, so
  the cross-discriminant is the same with the roles of `A` and `B` exchanged.
* `AbelianVariety.crossDiscr_compTracePairing_self`: for `B = A` the cross-discriminant of a family
  with itself is the square of its regular discriminant.

The formula for the endomorphism ring of a power `Aⁿ` is
`AbelianVariety.regularDiscr_end_pi`, in
`TauCeti.AlgebraicGeometry.AbelianVariety.End.Discriminant`.

## References

* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995): §4, definition of the cross-discriminant before Lemma 4.2, and Lemma 5.1, the
  discriminant of the endomorphism ring of `A × B`.
-/

public section

open CategoryTheory Module Algebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### The composition trace pairing -/

/-- Composition `Hom(B, A) × Hom(A, B) → End A`, sending `(u, v)` to `u ∘ v`, the homomorphism
`v` followed by `u`, as a `ℤ`-bilinear map. The homomorphism groups are written additively through
`Additive`. -/
def compEnd (A B : AbelianVariety K) : Additive (B ⟶ A) →ₗ[ℤ] Additive (A ⟶ B) →ₗ[ℤ] End A :=
  LinearMap.mk₂ ℤ (fun u v ↦ End.ofHom (v.toMul ≫ u.toMul))
    (fun u u' v ↦ End.ext (by simp))
    (fun n u v ↦ End.ext (by rw [End.toHom_zsmul]; simp))
    (fun u v v' ↦ End.ext (by simp))
    (fun n u v ↦ End.ext (by rw [End.toHom_zsmul]; simp))

variable {A B : AbelianVariety K}

@[simp]
lemma toHom_compEnd (u : Additive (B ⟶ A)) (v : Additive (A ⟶ B)) :
    (compEnd A B u v).toHom = v.toMul ≫ u.toMul :=
  End.toHom_ofHom _

variable (A B) in
/-- The **composition trace pairing** `Hom(B, A) × Hom(A, B) → ℤ`, sending `(u, v)` to the regular
trace of `u ∘ v` in `End A`: the trace over `ℤ` of left multiplication by `u ∘ v` on the whole
endomorphism ring. Its cross-discriminant on bases of the two homomorphism groups is the
Masser–Wüstholz cross-discriminant `c(Hom(B, A), Hom(A, B))`. -/
def compTracePairing : Additive (B ⟶ A) →ₗ[ℤ] Additive (A ⟶ B) →ₗ[ℤ] ℤ :=
  (compEnd A B).compr₂ ((LinearMap.trace ℤ (End A)).comp (Algebra.lmul ℤ (End A)).toLinearMap)

lemma compTracePairing_apply (u : Additive (B ⟶ A)) (v : Additive (A ⟶ B)) :
    compTracePairing A B u v = LinearMap.trace ℤ (End A) (LinearMap.mulLeft ℤ (compEnd A B u v)) :=
  (rfl)

/-! ### The block decomposition of `End (A × B)` -/

namespace prod

@[simp]
private lemma lift_id_one_fst_assoc {Z : AbelianVariety K} (h : A ⟶ Z) :
    lift (𝟙 A) (1 : A ⟶ B) ≫ fst A B ≫ h = h := by
  rw [← Category.assoc, lift_fst, Category.id_comp]

@[simp]
private lemma lift_id_one_snd_assoc {Z : AbelianVariety K} (h : B ⟶ Z) :
    lift (𝟙 A) (1 : A ⟶ B) ≫ snd A B ≫ h = 1 := by
  rw [← Category.assoc, lift_snd, Hom.one_comp]

@[simp]
private lemma lift_one_id_fst_assoc {Z : AbelianVariety K} (h : A ⟶ Z) :
    lift (1 : B ⟶ A) (𝟙 B) ≫ fst A B ≫ h = 1 := by
  rw [← Category.assoc, lift_fst, Hom.one_comp]

@[simp]
private lemma lift_one_id_snd_assoc {Z : AbelianVariety K} (h : B ⟶ Z) :
    lift (1 : B ⟶ A) (𝟙 B) ≫ snd A B ≫ h = h := by
  rw [← Category.assoc, lift_snd, Category.id_comp]

variable (A B) in
/-- **The block decomposition of the endomorphism ring of a product.** An endomorphism `x` of
`A × B` is determined by its four components: the endomorphisms `A → A` and `B → B`, and the
homomorphisms `B → A` and `A → B`, obtained by restricting `x` to a factor and projecting to a
factor. This identifies `End (A × B)` additively with `(End A × End B) × (Hom(B, A) × Hom(A, B))`;
multiplication becomes block matrix multiplication (`prod.endLinearEquiv_mul`). -/
def endLinearEquiv :
    End (prod A B) ≃ₗ[ℤ] (End A × End B) × (Additive (B ⟶ A) × Additive (A ⟶ B)) :=
  AddEquiv.toIntLinearEquiv
    { toFun x := ((End.ofHom (lift (𝟙 A) 1 ≫ x.toHom ≫ fst A B),
          End.ofHom (lift 1 (𝟙 B) ≫ x.toHom ≫ snd A B)),
        (Additive.ofMul (lift 1 (𝟙 B) ≫ x.toHom ≫ fst A B),
          Additive.ofMul (lift (𝟙 A) 1 ≫ x.toHom ≫ snd A B)))
      invFun w := End.ofHom
        ((fst A B ≫ w.1.1.toHom ≫ lift (𝟙 A) 1 * fst A B ≫ w.2.2.toMul ≫ lift 1 (𝟙 B)) *
          (snd A B ≫ w.2.1.toMul ≫ lift (𝟙 A) 1 * snd A B ≫ w.1.2.toHom ≫ lift 1 (𝟙 B)))
      left_inv x := End.ext <| by
        -- Split `x` through the factors on the source side, then each restriction of `x` to a
        -- factor through the factors on the target side.
        rw [End.toHom_ofHom]
        conv_rhs => rw [← Category.id_comp x.toHom, comp_eq_mul]
        rw [Category.id_comp, Category.id_comp, eq_mul (lift (𝟙 A) 1 ≫ x.toHom),
          eq_mul (lift 1 (𝟙 B) ≫ x.toHom)]
        simp only [Hom.comp_mul, Category.assoc, toMul_ofMul, End.toHom_ofHom]
      right_inv w := by
        ext <;> simp [Hom.comp_mul, Hom.mul_comp]
      map_add' x y := by
        ext <;> simp [Hom.comp_mul, Hom.mul_comp] }

@[simp]
lemma toHom_endLinearEquiv_fst_fst (x : End (prod A B)) :
    (endLinearEquiv A B x).1.1.toHom = lift (𝟙 A) 1 ≫ x.toHom ≫ fst A B :=
  End.toHom_ofHom _

@[simp]
lemma toHom_endLinearEquiv_fst_snd (x : End (prod A B)) :
    (endLinearEquiv A B x).1.2.toHom = lift 1 (𝟙 B) ≫ x.toHom ≫ snd A B :=
  End.toHom_ofHom _

@[simp]
lemma toMul_endLinearEquiv_snd_fst (x : End (prod A B)) :
    (endLinearEquiv A B x).2.1.toMul = lift 1 (𝟙 B) ≫ x.toHom ≫ fst A B :=
  (rfl)

@[simp]
lemma toMul_endLinearEquiv_snd_snd (x : End (prod A B)) :
    (endLinearEquiv A B x).2.2.toMul = lift (𝟙 A) 1 ≫ x.toHom ≫ snd A B :=
  (rfl)

@[simp]
lemma toHom_endLinearEquiv_symm_apply
    (w : (End A × End B) × (Additive (B ⟶ A) × Additive (A ⟶ B))) :
    ((endLinearEquiv A B).symm w).toHom =
      (fst A B ≫ w.1.1.toHom ≫ lift (𝟙 A) 1 * fst A B ≫ w.2.2.toMul ≫ lift 1 (𝟙 B)) *
        (snd A B ≫ w.2.1.toMul ≫ lift (𝟙 A) 1 * snd A B ≫ w.1.2.toHom ≫ lift 1 (𝟙 B)) :=
  End.toHom_ofHom _

/-- `comp_eq_mul` for a composite `p ≫ y ≫ x ≫ q` split between `y` and `x`. -/
private lemma comp_comp_eq_mul {C D : AbelianVariety K} (p : C ⟶ prod A B)
    (y x : prod A B ⟶ prod A B) (q : prod A B ⟶ D) :
    p ≫ y ≫ x ≫ q = (p ≫ y ≫ fst A B) ≫ lift (𝟙 A) 1 ≫ x ≫ q *
      (p ≫ y ≫ snd A B) ≫ lift 1 (𝟙 B) ≫ x ≫ q := by
  simpa only [Category.assoc] using comp_eq_mul (p ≫ y) (x ≫ q)

/-- **Multiplication in `End (A × B)` is block matrix multiplication.** Writing an endomorphism as
the matrix `[[a, u], [v, d]]` of its components `a : A → A`, `u : B → A`, `v : A → B` and
`d : B → B`, the components of a product `x * y` (first `y`, then `x`) are those of the matrix
product, each entry a sum of composites. -/
theorem endLinearEquiv_mul (x y : End (prod A B)) :
    endLinearEquiv A B (x * y) =
      (((endLinearEquiv A B x).1.1 * (endLinearEquiv A B y).1.1 +
          compEnd A B (endLinearEquiv A B x).2.1 (endLinearEquiv A B y).2.2,
        compEnd B A (endLinearEquiv A B x).2.2 (endLinearEquiv A B y).2.1 +
          (endLinearEquiv A B x).1.2 * (endLinearEquiv A B y).1.2),
       (Additive.ofMul ((endLinearEquiv A B y).2.1.toMul ≫ (endLinearEquiv A B x).1.1.toHom) +
          Additive.ofMul ((endLinearEquiv A B y).1.2.toHom ≫ (endLinearEquiv A B x).2.1.toMul),
        Additive.ofMul ((endLinearEquiv A B y).1.1.toHom ≫ (endLinearEquiv A B x).2.2.toMul) +
          Additive.ofMul ((endLinearEquiv A B y).2.2.toMul ≫ (endLinearEquiv A B x).1.2.toHom)))
    := by
  ext
  · rw [toHom_endLinearEquiv_fst_fst, End.toHom_mul, Category.assoc, comp_comp_eq_mul]
    simp
  · rw [toHom_endLinearEquiv_fst_snd, End.toHom_mul, Category.assoc, comp_comp_eq_mul]
    simp
  · rw [toMul_endLinearEquiv_snd_fst, End.toHom_mul, Category.assoc, comp_comp_eq_mul]
    simp
  · rw [toMul_endLinearEquiv_snd_snd, End.toHom_mul, Category.assoc, comp_comp_eq_mul]
    simp

end prod

/-! ### Traces on `End (A × B)` -/

section Trace

open LinearMap (mulLeft trace)

variable {X Y : AbelianVariety K}

/-- Postcomposition `u ↦ u ≫ a` by an endomorphism `a` of `X`, on the homomorphisms `Y ⟶ X`. -/
private def postcomp (Y : AbelianVariety K) (a : End X) :
    Additive (Y ⟶ X) →ₗ[ℤ] Additive (Y ⟶ X) :=
  (MonoidHom.toAdditive (Hom.rightComp Y a.toHom)).toIntLinearMap

private lemma postcomp_apply (a : End X) (u : Additive (Y ⟶ X)) :
    postcomp Y a u = Additive.ofMul (u.toMul ≫ a.toHom) := by
  simp [postcomp]

/-- Precomposition `u ↦ f ≫ u` by `f : X ⟶ Y`, from the homomorphisms `Y ⟶ X` to `End X`. -/
private def precompToEnd (f : X ⟶ Y) : Additive (Y ⟶ X) →ₗ[ℤ] End X where
  toFun u := End.ofHom (f ≫ u.toMul)
  map_add' u u' := End.ext (by simp)
  map_smul' n u := End.ext (by rw [End.toHom_zsmul]; simp)

/-- Precomposition `x ↦ g ≫ x` by `g : Y ⟶ X`, from `End X` to the homomorphisms `Y ⟶ X`. -/
private def precompOfEnd (g : Y ⟶ X) : End X →ₗ[ℤ] Additive (Y ⟶ X) where
  toFun x := Additive.ofMul (g ≫ x.toHom)
  map_add' x y := by simp
  map_smul' n x := by rw [End.toHom_zsmul, Hom.comp_zpow, ofMul_zpow, eq_intCast, Int.cast_id]

/-- Postcomposition `v ↦ v ≫ g` by `g : Y ⟶ X`, from the homomorphisms `X ⟶ Y` to `End X`. -/
private def postcompToEnd (g : Y ⟶ X) : Additive (X ⟶ Y) →ₗ[ℤ] End X where
  toFun v := End.ofHom (v.toMul ≫ g)
  map_add' v v' := End.ext (by simp)
  map_smul' n v := End.ext (by rw [End.toHom_zsmul]; simp)

/-- Postcomposition `x ↦ x ≫ f` by `f : X ⟶ Y`, from `End X` to the homomorphisms `X ⟶ Y`. -/
private def postcompOfEnd (f : X ⟶ Y) : End X →ₗ[ℤ] Additive (X ⟶ Y) where
  toFun x := Additive.ofMul (x.toHom ≫ f)
  map_add' x y := by simp
  map_smul' n x := by rw [End.toHom_zsmul, Hom.zpow_comp, ofMul_zpow, eq_intCast, Int.cast_id]

section QuasiInverse

variable {f : X ⟶ Y} {g : Y ⟶ X} {n : ℤ} (hfg : f ≫ g = mulBy X n) (hgf : g ≫ f = mulBy Y n)

include hgf in
private lemma precompOfEnd_comp_precompToEnd :
    precompOfEnd g ∘ₗ precompToEnd f = n • LinearMap.id := by
  ext u
  simp [precompOfEnd, precompToEnd, ← Category.assoc, hgf, mulBy_eq_zpow]

include hfg in
private lemma precompToEnd_comp_precompOfEnd :
    precompToEnd f ∘ₗ precompOfEnd g = n • LinearMap.id := by
  refine LinearMap.ext fun x ↦ End.ext ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, End.toHom_zsmul]
  simp [precompOfEnd, precompToEnd, ← Category.assoc, hfg, mulBy_eq_zpow]

/-- A linear map between torsion-free groups with a left inverse up to multiplication by
`n ≠ 0` is injective. -/
private lemma injective_of_comp_eq_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.IsTorsionFree ℤ M] (hn : n ≠ 0) {P : M →ₗ[ℤ] N} {Q : N →ₗ[ℤ] M}
    (h : Q ∘ₗ P = n • LinearMap.id) : Function.Injective P := by
  refine Function.Injective.of_comp (f := Q) ?_
  rw [← LinearMap.coe_comp, h]
  exact (IsRegular.of_ne_zero hn).isSMulRegular

include hfg in
/-- If `f ≫ g` is multiplication by `n ≠ 0` and the homomorphisms `Y ⟶ X` are finitely generated,
so is `End X`. -/
private lemma finite_end (hn : n ≠ 0) [Module.Finite ℤ (Additive (Y ⟶ X))] :
    Module.Finite ℤ (End X) :=
  Module.Finite.of_injective _ (injective_of_comp_eq_smul hn (precompToEnd_comp_precompOfEnd hfg))

include hgf in
/-- If `g ≫ f` is multiplication by `n ≠ 0` and `End X` is finitely generated, so are the
homomorphisms `Y ⟶ X`. -/
private lemma finite_hom_of_finite_end (hn : n ≠ 0) [Module.Finite ℤ (End X)] :
    Module.Finite ℤ (Additive (Y ⟶ X)) :=
  Module.Finite.of_injective _ (injective_of_comp_eq_smul hn (precompOfEnd_comp_precompToEnd hgf))

include hgf in
/-- If `g ≫ f` is multiplication by `n ≠ 0` and `End X` is finitely generated, so are the
homomorphisms `X ⟶ Y`. -/
private lemma finite_hom_of_finite_end' (hn : n ≠ 0) [Module.Finite ℤ (End X)] :
    Module.Finite ℤ (Additive (X ⟶ Y)) := by
  have h : postcompOfEnd f ∘ₗ postcompToEnd g = n • LinearMap.id := by
    ext v
    simp [postcompOfEnd, postcompToEnd, hgf, mulBy_eq_zpow]
  exact Module.Finite.of_injective _ (injective_of_comp_eq_smul hn h)

include hfg hgf in
/-- If `f : X ⟶ Y` and `g : Y ⟶ X` compose both ways to multiplication by `n ≠ 0`, then the
homomorphisms `Y ⟶ X` and the endomorphisms of `X` have the same rank. -/
private lemma finrank_hom_eq_finrank_end (hn : n ≠ 0) [Module.Finite ℤ (Additive (Y ⟶ X))] :
    finrank ℤ (Additive (Y ⟶ X)) = finrank ℤ (End X) := by
  have := finite_end hfg hn
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective
      (injective_of_comp_eq_smul hn (precompOfEnd_comp_precompToEnd hgf)))
    (LinearMap.finrank_le_finrank_of_injective
      (injective_of_comp_eq_smul hn (precompToEnd_comp_precompOfEnd hfg)))

include hfg hgf in
/-- If `f : X ⟶ Y` and `g : Y ⟶ X` compose both ways to multiplication by `n ≠ 0`, then
postcomposition with `a ∈ End X` has the same trace on the homomorphisms `Y ⟶ X` as left
multiplication by `a` on `End X`. -/
private lemma trace_postcomp (hn : n ≠ 0) [Module.Finite ℤ (Additive (Y ⟶ X))] (a : End X) :
    trace ℤ _ (postcomp Y a) = trace ℤ (End X) (mulLeft ℤ a) := by
  have := finite_end hfg hn
  refine mul_left_cancel₀ hn (LinearMap.mul_trace_eq_mul_trace_of_comp_eq_smul _ _ n
    (precompOfEnd_comp_precompToEnd hgf) (precompToEnd_comp_precompOfEnd hfg) ?_)
  refine LinearMap.ext fun u ↦ End.ext ?_
  simp [precompToEnd, postcomp_apply]

end QuasiInverse

variable [Module.Finite ℤ (End A)] [Module.Finite ℤ (End B)] [Module.Finite ℤ (Additive (B ⟶ A))]
  [Module.Finite ℤ (Additive (A ⟶ B))]

/-- Left multiplication on `End (A × B)` by the endomorphism `a` of the factor `A` acts by `a` on
the components `A → A` and `B → A`, and kills the others. -/
private lemma trace_mulLeft_endLinearEquiv_symm_fst (a : End A) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((a, 0), (0, 0)))) =
      trace ℤ (End A) (mulLeft ℤ a) + trace ℤ _ (postcomp B a) := by
  rw [← LinearMap.trace_conj' _ (prod.endLinearEquiv A B)]
  have h : (prod.endLinearEquiv A B).conj
      (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((a, 0), (0, 0)))) =
      ((mulLeft ℤ a).prodMap 0).prodMap ((postcomp B a).prodMap 0) := by
    refine LinearMap.ext fun w ↦ ?_
    simp [LinearEquiv.conj_apply, prod.endLinearEquiv_mul, postcomp_apply]
  rw [h, LinearMap.trace_prodMap', LinearMap.trace_prodMap', LinearMap.trace_prodMap', map_zero,
    map_zero, add_zero, add_zero]

/-- Left multiplication on `End (A × B)` by the endomorphism `d` of the factor `B` acts by `d` on
the components `B → B` and `A → B`, and kills the others. -/
private lemma trace_mulLeft_endLinearEquiv_symm_snd (d : End B) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((0, d), (0, 0)))) =
      trace ℤ (End B) (mulLeft ℤ d) + trace ℤ _ (postcomp A d) := by
  rw [← LinearMap.trace_conj' _ (prod.endLinearEquiv A B)]
  have h : (prod.endLinearEquiv A B).conj
      (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((0, d), (0, 0)))) =
      ((0 : End A →ₗ[ℤ] End A).prodMap (mulLeft ℤ d)).prodMap
        ((0 : Additive (B ⟶ A) →ₗ[ℤ] Additive (B ⟶ A)).prodMap (postcomp A d)) := by
    refine LinearMap.ext fun w ↦ ?_
    simp [LinearEquiv.conj_apply, prod.endLinearEquiv_mul, postcomp_apply]
  rw [h, LinearMap.trace_prodMap', LinearMap.trace_prodMap', LinearMap.trace_prodMap', map_zero,
    map_zero, zero_add, zero_add]

omit [Module.Finite ℤ (End A)] [Module.Finite ℤ (End B)] [Module.Finite ℤ (Additive (B ⟶ A))]
  [Module.Finite ℤ (Additive (A ⟶ B))] in
/-- A product of two elements of `End (A × B)` given by their blocks, as the element given by
the blocks of the product. -/
private lemma symm_mul_symm (x y : (End A × End B) × (Additive (B ⟶ A) × Additive (A ⟶ B))) :
    (prod.endLinearEquiv A B).symm x * (prod.endLinearEquiv A B).symm y =
      (prod.endLinearEquiv A B).symm (prod.endLinearEquiv A B
        ((prod.endLinearEquiv A B).symm x * (prod.endLinearEquiv A B).symm y)) :=
  ((prod.endLinearEquiv A B).symm_apply_apply _).symm

section QuasiInverse

variable {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0) (hφψ : φ ≫ ψ = mulBy A n)
  (hψφ : ψ ≫ φ = mulBy B n)

include hn hφψ hψφ in
/-- For isogenous `A` and `B`, left multiplication on `End (A × B)` by `a ∈ End A` has twice the
regular trace of `a` in `End A`. -/
private lemma trace_mulLeft_corner_fst (a : End A) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((a, 0), (0, 0)))) =
      2 * trace ℤ (End A) (mulLeft ℤ a) := by
  rw [trace_mulLeft_endLinearEquiv_symm_fst, trace_postcomp hφψ hψφ hn, two_mul]

include hn hφψ hψφ in
/-- For isogenous `A` and `B`, left multiplication on `End (A × B)` by `d ∈ End B` has twice the
regular trace of `d` in `End B`. -/
private lemma trace_mulLeft_corner_snd (d : End B) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((0, d), (0, 0)))) =
      2 * trace ℤ (End B) (mulLeft ℤ d) := by
  rw [trace_mulLeft_endLinearEquiv_symm_snd, trace_postcomp hψφ hφψ hn, two_mul]

include hn hφψ hψφ in
/-- On the block `End A` of `End (A × B)`, the regular trace form is twice that of `End A`. -/
private lemma regularTraceForm_corner_fst (x y : End A) :
    regularTraceForm ℤ (End (prod A B)) ((prod.endLinearEquiv A B).symm ((x, 0), (0, 0)))
      ((prod.endLinearEquiv A B).symm ((y, 0), (0, 0))) = 2 * regularTraceForm ℤ (End A) x y := by
  rw [regularTraceForm_apply_eq_trace_mulLeft, regularTraceForm_apply_eq_trace_mulLeft,
    symm_mul_symm, prod.endLinearEquiv_mul]
  simpa using trace_mulLeft_corner_fst hn hφψ hψφ (x * y)

include hn hφψ hψφ in
/-- On the block `End B` of `End (A × B)`, the regular trace form is twice that of `End B`. -/
private lemma regularTraceForm_corner_snd (x y : End B) :
    regularTraceForm ℤ (End (prod A B)) ((prod.endLinearEquiv A B).symm ((0, x), (0, 0)))
      ((prod.endLinearEquiv A B).symm ((0, y), (0, 0))) = 2 * regularTraceForm ℤ (End B) x y := by
  rw [regularTraceForm_apply_eq_trace_mulLeft, regularTraceForm_apply_eq_trace_mulLeft,
    symm_mul_symm, prod.endLinearEquiv_mul]
  simpa using trace_mulLeft_corner_snd hn hφψ hψφ (x * y)

include hn hφψ hψφ in
/-- The regular trace form of `End (A × B)` pairs the blocks `Hom(B, A)` and `Hom(A, B)` by twice
the composition trace pairing in `End A`. -/
private lemma regularTraceForm_corner_hom (u : Additive (B ⟶ A)) (v : Additive (A ⟶ B)) :
    regularTraceForm ℤ (End (prod A B)) ((prod.endLinearEquiv A B).symm ((0, 0), (u, 0)))
      ((prod.endLinearEquiv A B).symm ((0, 0), (0, v))) = 2 * compTracePairing A B u v := by
  rw [regularTraceForm_apply_eq_trace_mulLeft, compTracePairing_apply, symm_mul_symm,
    prod.endLinearEquiv_mul]
  simpa using trace_mulLeft_corner_fst hn hφψ hψφ (compEnd A B u v)

include hn hφψ hψφ in
/-- The regular trace form of `End (A × B)` pairs the blocks `Hom(A, B)` and `Hom(B, A)` by twice
the composition trace pairing in `End B`. -/
private lemma regularTraceForm_corner_hom' (u : Additive (B ⟶ A)) (v : Additive (A ⟶ B)) :
    regularTraceForm ℤ (End (prod A B)) ((prod.endLinearEquiv A B).symm ((0, 0), (0, v)))
      ((prod.endLinearEquiv A B).symm ((0, 0), (u, 0))) = 2 * compTracePairing B A v u := by
  rw [regularTraceForm_apply_eq_trace_mulLeft, compTracePairing_apply, symm_mul_symm,
    prod.endLinearEquiv_mul]
  simpa using trace_mulLeft_corner_snd hn hφψ hψφ (compEnd B A v u)

end QuasiInverse

end Trace

/-! ### The discriminant of `End (A × B)` -/

section Discriminant

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- The concatenation of families in the four blocks of `End (A × B)`. -/
private abbrev blockFamily (a : ι → End A) (d : κ → End B) (u : μ → Additive (B ⟶ A))
    (v : μ → Additive (A ⟶ B)) : (ι ⊕ κ) ⊕ (μ ⊕ μ) → End (prod A B) :=
  Sum.elim (Sum.elim (fun i ↦ (prod.endLinearEquiv A B).symm ((a i, 0), (0, 0)))
      (fun i ↦ (prod.endLinearEquiv A B).symm ((0, d i), (0, 0))))
    (Sum.elim (fun i ↦ (prod.endLinearEquiv A B).symm ((0, 0), (u i, 0)))
      (fun i ↦ (prod.endLinearEquiv A B).symm ((0, 0), (0, v i))))

/-- The Peirce block formula for families in the four blocks of `End (A × B)`, with respect to the
idempotents projecting onto the two factors. All traces are taken on `End (A × B)`. -/
private lemma regularDiscr_blockFamily (a : ι → End A) (d : κ → End B)
    (u : μ → Additive (B ⟶ A)) (v : μ → Additive (A ⟶ B)) :
    regularDiscr ℤ (blockFamily a d u v) = (-1) ^ Fintype.card μ *
      regularDiscr ℤ (fun i ↦ (prod.endLinearEquiv A B).symm ((a i, 0), (0, 0))) *
      regularDiscr ℤ (fun i ↦ (prod.endLinearEquiv A B).symm ((0, d i), (0, 0))) *
      (Matrix.of fun i j ↦ regularTraceForm ℤ (End (prod A B))
        ((prod.endLinearEquiv A B).symm ((0, 0), (u i, 0)))
        ((prod.endLinearEquiv A B).symm ((0, 0), (0, v j)))).det ^ 2 :=
  regularDiscr_peirce (e := (prod.endLinearEquiv A B).symm ((1, 0), (0, 0)))
    (f := (prod.endLinearEquiv A B).symm ((0, 1), (0, 0)))
    ((prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))
    ((prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul])) _ _ _ _
    (fun _ ↦ (prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))
    (fun _ ↦ (prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))
    (fun _ ↦ (prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))
    (fun _ ↦ (prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))

/-- The regular discriminant of `End (A × B)` in a basis concatenated from bases of its four
blocks. -/
private lemma regularDiscr_basis_blockFamily [Module.Finite ℤ (Additive (B ⟶ A))]
    [Module.Finite ℤ (Additive (A ⟶ B))] {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0)
    (hφψ : φ ≫ ψ = mulBy A n) (hψφ : ψ ≫ φ = mulBy B n) (a : ι → End A) (d : κ → End B)
    (u : μ → Additive (B ⟶ A)) (v : μ → Additive (A ⟶ B)) :
    regularDiscr ℤ (blockFamily a d u v) = (-1) ^ Fintype.card μ * 2 ^ Fintype.card ι *
      2 ^ Fintype.card κ * 2 ^ (2 * Fintype.card μ) * (compTracePairing A B).crossDiscr u v *
      regularDiscr ℤ a * regularDiscr ℤ d := by
  have := finite_end hφψ hn
  have := finite_end hψφ hn
  have hdiscA : regularDiscr ℤ (fun i ↦ (prod.endLinearEquiv A B).symm ((a i, 0), (0, 0))) =
      2 ^ Fintype.card ι * regularDiscr ℤ a := by
    rw [regularDiscr_def, regularDiscr_def, ← Matrix.det_smul]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      simp [regularTraceForm_corner_fst hn hφψ hψφ])
  have hdiscD : regularDiscr ℤ (fun i ↦ (prod.endLinearEquiv A B).symm ((0, d i), (0, 0))) =
      2 ^ Fintype.card κ * regularDiscr ℤ d := by
    rw [regularDiscr_def, regularDiscr_def, ← Matrix.det_smul]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      simp [regularTraceForm_corner_snd hn hφψ hψφ])
  have hdetP : (Matrix.of fun i j ↦ regularTraceForm ℤ (End (prod A B))
      ((prod.endLinearEquiv A B).symm ((0, 0), (u i, 0)))
      ((prod.endLinearEquiv A B).symm ((0, 0), (0, v j)))).det ^ 2 =
      2 ^ (2 * Fintype.card μ) * (compTracePairing A B).crossDiscr u v := by
    rw [LinearMap.crossDiscr_def, pow_mul', ← mul_pow, ← Matrix.det_smul]
    exact congrArg (fun M : Matrix μ μ ℤ ↦ M.det ^ 2) (Matrix.ext fun i j ↦ by
      simp [regularTraceForm_corner_hom hn hφψ hψφ])
  rw [regularDiscr_blockFamily, hdiscA, hdiscD, hdetP]
  ring

/-- **The discriminant of the endomorphism ring of a product of isogenous abelian varieties.**
Let `A` and `B` be isogenous abelian varieties, `m` the rank of `End A`, and take `ℤ`-bases of
`End A`, `End B`, `Hom(B, A)` and `Hom(A, B)`, the last two indexed by the same type. Then the
regular discriminant of every `ℤ`-basis of `End (A × B)` is
`(-1) ^ m * 2 ^ (4 * m) * c * disc (End A) * disc (End B)`, where `c` is the cross-discriminant of
the composition trace pairing `Hom(B, A) × Hom(A, B) → ℤ` on the bases of the homomorphism
groups. All discriminants use the trace of left multiplication on the whole endomorphism ring in
question. -/
theorem regularDiscr_end_prod {φ : A ⟶ B} (hφ : IsIsogeny φ) {ν : Type*} [Fintype ν]
    [DecidableEq ν] (a : Basis ι ℤ (End A)) (d : Basis κ ℤ (End B))
    (u : Basis μ ℤ (Additive (B ⟶ A))) (v : Basis μ ℤ (Additive (A ⟶ B)))
    (c : Basis ν ℤ (End (prod A B))) :
    regularDiscr ℤ c =
      (-1) ^ Fintype.card ι * 2 ^ (4 * Fintype.card ι) * (compTracePairing A B).crossDiscr u v *
        regularDiscr ℤ a * regularDiscr ℤ d := by
  obtain ⟨ψ, hφψ, hψφ⟩ := hφ.exists_comp_eq_mulBy_deg
  have hn : ((deg φ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (deg_pos hφ).ne'
  have := Module.Finite.of_basis u
  have := Module.Finite.of_basis v
  have := finite_end hφψ hn
  have := finite_end hψφ hn
  -- All four blocks have the same rank.
  have hμι : Fintype.card μ = Fintype.card ι := by
    rw [← finrank_eq_card_basis u, ← finrank_eq_card_basis a]
    exact finrank_hom_eq_finrank_end hφψ hψφ hn
  have hμκ : Fintype.card μ = Fintype.card κ := by
    rw [← finrank_eq_card_basis v, ← finrank_eq_card_basis d]
    exact finrank_hom_eq_finrank_end hψφ hφψ hn
  -- The bases of the four blocks give a basis `w` of `End (A × B)`; any two `ℤ`-bases have the
  -- same regular discriminant.
  let w := ((a.prod d).prod (u.prod v)).map (prod.endLinearEquiv A B).symm
  have hw : ⇑w = blockFamily a d u v := by
    funext x
    rcases x with (i | i) | (i | i) <;> simp [w, Prod.mk_zero_zero]
  rw [← regularDiscr_eq_regularDiscr (w.reindex (w.indexEquiv c)) c, Basis.coe_reindex,
    regularDiscr_reindex, hw, regularDiscr_basis_blockFamily hn hφψ hψφ, ← hμκ, hμι]
  ring

end Discriminant

/-! ### Symmetry and the self-pairing -/

section Symmetry

open LinearMap (mulLeft trace)

/-- **Reversing the composition trace pairing.** Let `A` and `B` be isogenous abelian varieties,
with `End A` finitely generated. For `u : B ⟶ A` and `v : A ⟶ B`, the regular trace
of `v ∘ u` in `End B` equals the regular trace of `u ∘ v` in `End A`. -/
theorem compTracePairing_flip [Module.Finite ℤ (End A)] {φ : A ⟶ B} (hφ : IsIsogeny φ) :
    (compTracePairing B A).flip = compTracePairing A B := by
  obtain ⟨ψ, hφψ, hψφ⟩ := hφ.exists_comp_eq_mulBy_deg
  have hn : ((deg φ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (deg_pos hφ).ne'
  have := finite_hom_of_finite_end hψφ hn
  have := finite_hom_of_finite_end' hψφ hn
  have := finite_end hψφ hn
  -- Both sides are half the regular trace on `End (A × B)` of the two products of the
  -- off-diagonal blocks, which agree by symmetry of the regular trace form.
  refine LinearMap.ext₂ fun u v ↦ mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [LinearMap.flip_apply, ← regularTraceForm_corner_hom' hn hφψ hψφ,
    ← regularTraceForm_corner_hom hn hφψ hψφ]
  exact (regularTraceForm_isSymm ℤ _).eq _ _

/-- **The cross-discriminant is symmetric in `A` and `B`.** For isogenous abelian varieties `A`
and `B` with `End A` finitely generated, the cross-discriminant of families `u` in `Hom(B, A)` and
`v` in `Hom(A, B)` is the same whether the traces are taken in `End A` or in `End B`. -/
theorem crossDiscr_compTracePairing_comm [Module.Finite ℤ (End A)] {φ : A ⟶ B}
    (hφ : IsIsogeny φ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (u : ι → Additive (B ⟶ A)) (v : ι → Additive (A ⟶ B)) :
    (compTracePairing B A).crossDiscr v u = (compTracePairing A B).crossDiscr u v := by
  rw [← compTracePairing_flip hφ, LinearMap.crossDiscr_flip]

/-- On endomorphisms, the composition trace pairing is the regular trace form of `End A`. -/
lemma compTracePairing_self_apply (u v : Additive (A ⟶ A)) :
    compTracePairing A A u v =
      regularTraceForm ℤ (End A) (End.ofHom u.toMul) (End.ofHom v.toMul) := by
  rw [compTracePairing_apply, regularTraceForm_apply_eq_trace_mulLeft]
  congr 2
  exact End.ext (by simp)

/-- **The self cross-discriminant.** The cross-discriminant of the composition trace pairing of
`A` with itself, on a family `b` of endomorphisms used on both sides, is the square of the regular
discriminant of `b`. -/
theorem crossDiscr_compTracePairing_self {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → End A) :
    (compTracePairing A A).crossDiscr (fun i ↦ Additive.ofMul (b i).toHom)
      (fun i ↦ Additive.ofMul (b i).toHom) = regularDiscr ℤ b ^ 2 := by
  rw [LinearMap.crossDiscr_def, regularDiscr_def]
  simp only [compTracePairing_self_apply, toMul_ofMul, End.ofHom_toHom]

end Symmetry

end

end TauCeti.AlgebraicGeometry.AbelianVariety
