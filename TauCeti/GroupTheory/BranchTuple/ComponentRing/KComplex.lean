/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.GroupTheory.BranchTuple.ComponentRing.Basic
import Mathlib.Tactic.Group
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Null-homotopies on the K-complex of the component ring

Let `c` be a conjugacy class of a group `G`, let `k` be a commutative ring and let
`R = TauCeti.ComponentRing k c` be the component ring, with generators `r_g` for `g ∈ c`. The
K-complex `K(R)` of `R` as a left module over itself (`TauCeti.kComplex`) is a complex of right
`R`-modules, right multiplication by `x` acting on the coefficients
(`TauCeti.kComplexMulRight`). This file shows that right multiplication by a generator `r_g` is
null-homotopic.

The homotopy `S_g : K(R)_q → K(R)_(q+1)` (`TauCeti.ComponentRing.kComplexHomotopy`) sends the
basis element `(w; s)` of a tuple `w` and a braid orbit `s` to `(b g b⁻¹, w; s)`, where `b` is the
ordered product of `w` followed by `s`; the prefix depends on `s` only through its ordered
product, which is an invariant of the braid orbit. It satisfies `d S_g + S_g d = (· r_g)`.
Consequently right multiplication by `r_g` induces zero on the homology of `K(R)`, and so does
right multiplication by any element killed by the augmentation `R → k`, since such an element is
a sum of products ending in a generator. In particular a stabilization sum `U` of positive block
length acts by zero on `H_q(K(R))`; combined with the stability of `U` on `R`, this is the input
for bounding the degrees in which `H_q(K(R))` is nonzero.

## Main declarations

* `TauCeti.ComponentRing.kComplexHomotopy`: the map `S_g`, with its value on a basis element
  `TauCeti.ComponentRing.kComplexHomotopy_single_single`.
* `TauCeti.ComponentRing.d_comp_kComplexHomotopy_add_kComplexHomotopy_comp_d` and
  `TauCeti.ComponentRing.d_comp_kComplexHomotopy_zero_eq_mapRange`: the identity
  `d S_g + S_g d = (· r_g)` in positive degrees and in degree zero.
* `TauCeti.ComponentRing.kComplexMulRightGenHomotopy`: the homotopy from right multiplication
  by `r_g` to zero.
* `TauCeti.ComponentRing.homologyMap_kComplexMulRight_eq_zero`: the augmentation ideal acts by
  zero on the homology of `K(R)`; `TauCeti.ComponentRing.homologyMap_kComplexMulRight_gen` and
  `TauCeti.ComponentRing.homologyMap_kComplexMulRight_stabilizationSum` for a generator and for
  the stabilization sum.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §4.1 and the proof of
  Lemma 4.11.
-/

public section

noncomputable section

open CategoryTheory MonoidAlgebra

namespace TauCeti

open BraidOrbitMonoid

namespace ComponentRing

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {c : ConjClasses G}

/-! ### The null-homotopy of right multiplication by a generator -/

/-- The conjugate `b g b⁻¹` of a member `g` of the conjugacy class `c`, again a member of `c`. -/
private def conjBy (g : c.carrier) (b : G) : c.carrier :=
  ⟨b * g * b⁻¹, c.conj_mem_carrier g.property b⟩

private theorem coe_conjBy (g : c.carrier) (b : G) : (conjBy g b : G) = b * g * b⁻¹ :=
  (rfl)

variable (k c) in
/-- The map `S_g : K(R)_q → K(R)_(q+1)` of the K-complex of the component ring `R`: it sends the
basis element `(w; s)` of a tuple `w` and a braid orbit `s` to `(b g b⁻¹, w; s)`, where `b` is
the ordered product of `w` followed by `s`. It is a homotopy from right multiplication by the
generator `r_g` to zero (`TauCeti.ComponentRing.kComplexMulRightGenHomotopy`). -/
def kComplexHomotopy (g : c.carrier) (q : ℕ) :
    ((Fin q → c.carrier) →₀ ComponentRing k c.carrier) →ₗ[k]
      (Fin (q + 1) → c.carrier) →₀ ComponentRing k c.carrier :=
  Finsupp.lsum k fun w ↦
    (Finsupp.lsum k fun s ↦
        Finsupp.lsingle (Fin.cons (conjBy g (product (ofTuple w * s))) w) ∘ₗ lsingle s) ∘ₗ
      (coeffLinearEquiv k).toLinearMap

private theorem kComplexHomotopy_single_single_conjBy (g : c.carrier) {q : ℕ}
    (w : Fin q → c.carrier) (s : BraidOrbitMonoid c.carrier) (a : k) :
    kComplexHomotopy k c g q (Finsupp.single w (single s a)) =
      Finsupp.single (Fin.cons (conjBy g (product (ofTuple w * s))) w) (single s a) := by
  simp [kComplexHomotopy]

/-- The map `S_g` on a basis element `(w; s)`: it prepends the conjugate `b g b⁻¹` of `g` by the
ordered product `b` of `w` followed by `s`. -/
@[simp]
theorem kComplexHomotopy_single_single (g : c.carrier) {q : ℕ} (w : Fin q → c.carrier)
    (s : BraidOrbitMonoid c.carrier) (a : k) :
    kComplexHomotopy k c g q (Finsupp.single w (single s a)) =
      Finsupp.single
        (Fin.cons ⟨product (ofTuple w * s) * g * (product (ofTuple w * s))⁻¹,
          c.conj_mem_carrier g.property _⟩ w) (single s a) :=
  kComplexHomotopy_single_single_conjBy g w s a

/-- `S_g` on the empty tuple and the empty braid orbit is the one-term tuple `(g)`. -/
@[simp]
theorem kComplexHomotopy_zero_single_one (g : c.carrier) (w : Fin 0 → c.carrier) :
    kComplexHomotopy k c g 0 (Finsupp.single w 1) = Finsupp.single ![g] 1 := by
  rw [one_def, kComplexHomotopy_single_single]
  congr 2
  exacts [Subtype.ext (by simp), Subsingleton.elim _ _]

/-- The ordered product of the braid orbit of a tuple is its last partial product. -/
private theorem product_ofTuple_eq_partialProd {q : ℕ} (w : Fin q → c.carrier) :
    product (ofTuple w) = Fin.partialProd (fun j ↦ (w j : G)) (Fin.last q) := by
  rw [product_ofTuple, BranchTuple.product_def, Fin.partialProd_last_eq_prod_ofFn]

/-- Left multiplication by a generator on a basis element of the component ring. -/
private theorem gen_mul_single (a : c.carrier) (s : BraidOrbitMonoid c.carrier) (r : k) :
    gen k a * single s r = single (PresentedMonoid.of (HurwitzRel c.carrier) a * s) r := by
  rw [gen_def, single_mul_single, one_mul]

/-- The face `∂₀ S_g` of the null-homotopy: deleting the prepended entry acts on `(w; s)` by
right multiplication by `r_g`. -/
private theorem d_kComplexHomotopy_first (g : c.carrier) {q : ℕ} (w : Fin q → c.carrier)
    (s : BraidOrbitMonoid c.carrier) (a : k) :
    gen k (KComplex.suffixConj (Fin.cons (conjBy g (product (ofTuple w * s))) w :
        Fin (q + 1) → c.carrier) 0) • single s a = single s a * gen k g := by
  rw [smul_eq_mul, gen_mul_single, gen_def, single_mul_single, mul_one,
    mul_of_eq_of_mul (fun h x hx ↦ c.conj_mem_carrier hx h) s (a := g)]
  rw [KComplex.coe_suffixConj_cons_zero, coe_conjBy, map_mul, product_ofTuple_eq_partialProd]
  group

/-- **The null-homotopy identity in positive degrees**: `d S_g + S_g d` is right multiplication
by the generator `r_g` on `K(R)_(q+1)`. -/
theorem d_comp_kComplexHomotopy_add_kComplexHomotopy_comp_d (g : c.carrier) (q : ℕ) :
    KComplex.d k (ComponentRing k c.carrier) (gen k) (q + 1) ∘ₗ kComplexHomotopy k c g (q + 1) +
        kComplexHomotopy k c g q ∘ₗ KComplex.d k (ComponentRing k c.carrier) (gen k) q =
      Finsupp.mapRange.linearMap
        ((LinearMap.toSpanSingleton _ _ (gen k g)).restrictScalars k) := by
  refine Finsupp.lhom_ext fun w y ↦ ?_
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [Finsupp.single_add, map_add, hy, hz]
  | single s a =>
    -- The faces `∂ᵢ₊₁ S_g` cancel against `S_g ∂ᵢ`, leaving `∂₀ S_g`, right multiplication.
    have hS (i : Fin (q + 1)) :
        kComplexHomotopy k c g q
            (Finsupp.single (i.removeNth w) (gen k (KComplex.suffixConj w i) • single s a)) =
          Finsupp.single
            (i.succ.removeNth (Fin.cons (conjBy g (product (ofTuple w * s))) w :
              Fin (q + 2) → c.carrier))
            (gen k (KComplex.suffixConj (Fin.cons (conjBy g (product (ofTuple w * s))) w :
              Fin (q + 2) → c.carrier) i.succ) • single s a) := by
      rw [smul_eq_mul, gen_mul_single, kComplexHomotopy_single_single_conjBy,
        Fin.removeNth_succ_cons, KComplex.suffixConj_cons_succ, smul_eq_mul, gen_mul_single,
        ← mul_assoc, map_mul, map_mul, map_mul, product_of, product_ofTuple_eq_partialProd,
        product_ofTuple_eq_partialProd, KComplex.partialProd_removeNth_mul_suffixConj]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      kComplexHomotopy_single_single_conjBy, KComplex.d_single, KComplex.d_single, map_sum,
      Fin.sum_univ_succ]
    simp only [map_zsmul, hS]
    rw [Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul,
      d_kComplexHomotopy_first, add_assoc, ← Finset.sum_add_distrib]
    simp [pow_succ]

/-- **The null-homotopy identity in degree zero**: `d S_g` is right multiplication by the
generator `r_g` on `K(R)_0`. -/
theorem d_comp_kComplexHomotopy_zero_eq_mapRange (g : c.carrier) :
    KComplex.d k (ComponentRing k c.carrier) (gen k) 0 ∘ₗ kComplexHomotopy k c g 0 =
      Finsupp.mapRange.linearMap
        ((LinearMap.toSpanSingleton _ _ (gen k g)).restrictScalars k) := by
  refine Finsupp.lhom_ext fun w y ↦ ?_
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [Finsupp.single_add, map_add, hy, hz]
  | single s a =>
    rw [LinearMap.comp_apply, kComplexHomotopy_single_single_conjBy, KComplex.d_single,
      Fin.sum_univ_one, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul,
      d_kComplexHomotopy_first]
    simp

/-- The components of the null-homotopy, `S_g : K(R)_i → K(R)_(i+1)`, indexed by the pairs of
degrees related by the complex shape. -/
private def homotopyHom (g : c.carrier) (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    (kComplex k (gen k) (isHurwitzFamily_gen c) (ComponentRing k c.carrier)).X i ⟶
      (kComplex k (gen k) (isHurwitzFamily_gen c) (ComponentRing k c.carrier)).X j :=
  ModuleCat.ofHom (kComplexHomotopy k c g i) ≫
    eqToHom (congrArg (kComplex k (gen k) (isHurwitzFamily_gen c) _).X hij)

private theorem homotopyHom_succ (g : c.carrier) (i : ℕ) :
    homotopyHom (k := k) g i (i + 1) rfl = ModuleCat.ofHom (kComplexHomotopy k c g i) := by
  simp [homotopyHom]

/-- Right multiplication by `r_g` is the null-homotopic map of the homotopy `S_g`. -/
private theorem kComplexMulRight_gen_eq_nullHomotopicMap' (g : c.carrier) :
    kComplexMulRight k (gen k) (isHurwitzFamily_gen c) (gen k g) =
      Homotopy.nullHomotopicMap' (homotopyHom g) := by
  -- In both cases the right side is a composite or sum of `ModuleCat.ofHom`s between the terms
  -- of the complex, which `rw` cannot fold because those terms are not syntactically
  -- `ModuleCat.of`; it is by definition `ModuleCat.ofHom` of the corresponding linear map.
  ext q : 1
  cases q with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 0 + 1) rfl
      (fun l hl ↦ by simp at hl), homotopyHom_succ, kComplex_d, kComplexMulRight_f]
    exact congrArg ModuleCat.ofHom (d_comp_kComplexHomotopy_zero_eq_mapRange g).symm
  | succ q =>
    rw [Homotopy.nullHomotopicMap'_f (k₂ := q + 1 + 1) (k₀ := q) rfl rfl, homotopyHom_succ,
      homotopyHom_succ, kComplex_d, kComplex_d, kComplexMulRight_f]
    exact congrArg ModuleCat.ofHom
      ((add_comm _ _).trans (d_comp_kComplexHomotopy_add_kComplexHomotopy_comp_d g q)).symm

variable (k) in
/-- **Right multiplication by a generator is null-homotopic.** The maps `S_g` of
`TauCeti.ComponentRing.kComplexHomotopy` form a homotopy from right multiplication by `r_g` on the
K-complex of the component ring to zero. -/
def kComplexMulRightGenHomotopy (g : c.carrier) :
    Homotopy (kComplexMulRight k (gen k) (isHurwitzFamily_gen c) (gen k g)) 0 :=
  (Homotopy.ofEq (kComplexMulRight_gen_eq_nullHomotopicMap' g)).trans (Homotopy.nullHomotopy' _)

/-- The homotopy `kComplexMulRightGenHomotopy` is `S_g` from degree `i` to degree `i + 1`. -/
@[simp]
theorem kComplexMulRightGenHomotopy_hom (g : c.carrier) (i : ℕ) :
    (kComplexMulRightGenHomotopy k g).hom i (i + 1) =
      ModuleCat.ofHom (kComplexHomotopy k c g i) := by
  rw [kComplexMulRightGenHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Homotopy.nullHomotopy'_hom, Pi.zero_apply, Pi.zero_apply, zero_add,
    dite_eq_left (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl), homotopyHom_succ]

/-- Right multiplication by a generator `r_g` induces zero on the homology of the K-complex of the
component ring. -/
theorem homologyMap_kComplexMulRight_gen (g : c.carrier) (q : ℕ) :
    HomologicalComplex.homologyMap
      (kComplexMulRight k (gen k) (isHurwitzFamily_gen c) (gen k g)) q = 0 := by
  rw [(kComplexMulRightGenHomotopy k g).homologyMap_eq, HomologicalComplex.homologyMap_zero]

/-- **The augmentation ideal kills the homology of `K(R)`.** Right multiplication by an element of
the component ring killed by the augmentation, that is an element with no component of length
zero, induces zero on every homology group of the K-complex of the component ring. -/
theorem homologyMap_kComplexMulRight_eq_zero {x : ComponentRing k c.carrier}
    (hx : augmentation k c.carrier x = 0) (q : ℕ) :
    HomologicalComplex.homologyMap (kComplexMulRight k (gen k) (isHurwitzFamily_gen c) x) q =
      0 := by
  -- Every element differs from its component of length zero by a sum of basis elements of
  -- positive length, and each of these is a product ending in a generator.
  suffices h : ∀ y : ComponentRing k c.carrier, HomologicalComplex.homologyMap
      (kComplexMulRight k (gen k) (isHurwitzFamily_gen c)
        (y - algebraMap k _ (augmentation k c.carrier y))) q = 0 by
    simpa [hx] using h x
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz =>
    rw [map_add, map_add, add_sub_add_comm, kComplexMulRight_add,
      HomologicalComplex.homologyMap_add, hy, hz, add_zero]
  | single s a =>
    obtain rfl | ⟨t, b, rfl⟩ := eq_one_or_exists_eq_mul_of s
    · simp [coe_algebraMap]
    · have hne : t * PresentedMonoid.of (HurwitzRel c.carrier) b ≠ 1 := fun h ↦ by
        simpa using congrArg length h
      rw [augmentation_single_of_ne_one hne, map_zero, sub_zero, ← mul_one a,
        ← single_mul_single, ← gen_def, kComplexMulRight_mul, HomologicalComplex.homologyMap_comp,
        homologyMap_kComplexMulRight_gen, Limits.comp_zero]

/-- A stabilization sum `U = ∑_(a ∈ c) r_a ^ m` of positive block length acts by zero on every
homology group of the K-complex of the component ring. -/
theorem homologyMap_kComplexMulRight_stabilizationSum [Fintype c.carrier] {m : ℕ} (hm : m ≠ 0)
    (q : ℕ) :
    HomologicalComplex.homologyMap (kComplexMulRight k (gen k) (isHurwitzFamily_gen c)
      (stabilizationSum k c.carrier m)) q = 0 :=
  homologyMap_kComplexMulRight_eq_zero (augmentation_stabilizationSum hm) q

end ComponentRing

end TauCeti
