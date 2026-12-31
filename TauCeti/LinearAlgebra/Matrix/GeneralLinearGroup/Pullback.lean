/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Pullback
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.RingTheory.LocalRing.Pullback
public import TauCeti.RingTheory.Pullback
public import TauCeti.RingTheory.TwoSidedIdeal.Double

import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Invertible matrices and algebraic `K₁` of a fibre product of rings

Let `π₁ : A₁ →+* Q` and `π₂ : A₂ →+* Q` be ring homomorphisms and let
`D = A₁ ×_Q A₂ = RingHom.pullback π₁ π₂` be their fibre product, with projections
`p₁ : D →+* A₁` and `p₂ : D →+* A₂`. Matrices over `D` are pairs of matrices over `A₁` and `A₂`
which agree over `Q` (`RingHom.pullbackMatrixEquiv`), and so are invertible matrices:

```text
GLₙ(D) ≃* GLₙ(A₁) ×_{GLₙ(Q)} GLₙ(A₂).
```

When at least one of `π₁` and `π₂` is surjective, `D` with `p₁`, `p₂` is a *Milnor square*, and
algebraic `K₁` satisfies the first exactness statement of the Mayer–Vietoris sequence

```text
K₁(D) ──(p₁, p₂)──▶ K₁(A₁) × K₁(A₂) ──(x, y) ↦ π₁(x) / π₂(y)──▶ K₁(Q),
```

namely: a pair of classes `(x, y)` with `π₁(x) = π₂(y)` in `K₁(Q)` comes from a class of `K₁(D)`.
After stabilizing representatives `u` and `v` of `x` and `y` to a common size,
`π₁(u)⁻¹ π₂(v)` becomes elementary over `Q`. Say `π₁` is surjective. Elementary matrices lift
through surjections (`RingHom.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq`), so there is an
elementary `e` over `A₁` with `π₁(e) = π₁(u)⁻¹ π₂(v)`. Then `π₁(u e) = π₂(v)`, so `(u e, v)` is an
invertible matrix over `D`, and its class maps to `([u e], [v]) = (x, y)`. Surjectivity of one
leg is used only to lift this elementary matrix.

The composite of the two maps is trivial for every commutative square, with no surjectivity
assumption (`TauCeti.AlgebraicK1.map_pullback_comm_sq`). Injectivity of `K₁(D) → K₁(A₁) × K₁(A₂)`
is not claimed, and is false in general.

## Main definitions

* `RingHom.pullbackGLEquiv`: the isomorphism of `GLₙ(A₁ ×_Q A₂)` with the fibre product subgroup
  of `GLₙ(A₁) × GLₙ(A₂)`.

## Main results

* `Matrix.GeneralLinearGroup.existsUnique_unitsMap_eq_and_unitsMap_eq`: invertible matrices glue
  uniquely over a commutative square of semirings which is a fibre product;
  `Matrix.GeneralLinearGroup.existsUnique_map_eq_and_map_eq` is the case of commutative rings.
* `TauCeti.exists_unitsMap_doubleFst_eq_and_unitsMap_doubleSnd_eq_one`: a matrix in the congruence
  subgroup `GLₙ(R, I)` lifts to an invertible matrix over the double `R ×_{R/I} R` whose second
  projection is the identity.
* `TauCeti.AlgebraicK1.map_pullback_comm_sq`: the square of algebraic `K₁` groups induced by the
  fibre product square commutes.
* `TauCeti.AlgebraicK1.mayerVietoris_exact`: exactness of
  `K₁(A₁ ×_Q A₂) → K₁(A₁) × K₁(A₂) → K₁(Q)` at the middle term, when `π₁` or `π₂` is surjective.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–4
  and Theorem 6.4.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Theorem 2.6.
-/

public section

noncomputable section

open Matrix

/-! ## Invertible matrices over a fibre product -/

namespace RingHom

variable {R S T : Type*} [Ring R] [Ring S] [Semiring T] (f : R →+* T) (g : S →+* T)
  (n : Type*) [Fintype n] [DecidableEq n]

/-- **Invertible matrices over a fibre product.** `GLₙ(R ×_T S)` is isomorphic to the subgroup of
pairs `(u₁, u₂)` in `GLₙ(R) × GLₙ(S)` whose images in `GLₙ(T)` agree, by sending an invertible
matrix to its two entrywise projections. This is `RingHom.pullbackUnitsEquiv` for the matrix
rings, transported along `RingHom.pullbackMatrixEquiv`. -/
def pullbackGLEquiv :
    GL n (f.pullback g) ≃*
      ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S))) :=
  (Units.mapEquiv (pullbackMatrixEquiv f g (n := n)).toMulEquiv).trans
    ((f.mapMatrix (m := n)).pullbackUnitsEquiv (g.mapMatrix (m := n)))

variable {n}

/-- The first component of `pullbackGLEquiv` is the entrywise first projection. -/
@[simp]
theorem coe_pullbackGLEquiv_apply_fst (u : GL n (f.pullback g)) :
    ((pullbackGLEquiv f g n u : GL n R × GL n S).1 : GL n R) =
      Units.map
        ((f.pullbackFst g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n R) u := by
  ext i j
  simp [pullbackGLEquiv]

/-- The second component of `pullbackGLEquiv` is the entrywise second projection. -/
@[simp]
theorem coe_pullbackGLEquiv_apply_snd (u : GL n (f.pullback g)) :
    ((pullbackGLEquiv f g n u : GL n R × GL n S).2 : GL n S) =
      Units.map
        ((f.pullbackSnd g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n S) u := by
  ext i j
  simp [pullbackGLEquiv]

/-- The invertible matrix over `R ×_T S` glued from a compatible pair `(u₁, u₂)` projects to `u₁`
over `R`. -/
@[simp]
theorem unitsMap_pullbackFst_pullbackGLEquiv_symm
    (v : ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S)))) :
    Units.map ((f.pullbackFst g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n R)
        ((pullbackGLEquiv f g n).symm v) = v.val.1 := by
  rw [← coe_pullbackGLEquiv_apply_fst, MulEquiv.apply_symm_apply]

/-- The invertible matrix over `R ×_T S` glued from a compatible pair `(u₁, u₂)` projects to `u₂`
over `S`. -/
@[simp]
theorem unitsMap_pullbackSnd_pullbackGLEquiv_symm
    (v : ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S)))) :
    Units.map ((f.pullbackSnd g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n S)
        ((pullbackGLEquiv f g n).symm v) = v.val.2 := by
  rw [← coe_pullbackGLEquiv_apply_snd, MulEquiv.apply_symm_apply]

end RingHom

namespace Matrix.GeneralLinearGroup

variable {R₁ R₂ R₃ R₄ n : Type*} [Fintype n] [DecidableEq n]

/-- **Gluing invertible matrices over a fibre-product square of semirings.** If every pair `(a, b)`
with `f' a = j b` is `(i r, f r)` for exactly one `r`, then invertible matrices over `R₂` and `R₃`
with the same image over `R₄` come from exactly one invertible matrix over `R₁`. For the fibre
product ring itself see `RingHom.pullbackGLEquiv`. -/
theorem existsUnique_unitsMap_eq_and_unitsMap_eq [Semiring R₁] [Semiring R₂] [Semiring R₃]
    [Semiring R₄] {i : R₁ →+* R₂} {f' : R₂ →+* R₄} {f : R₁ →+* R₃} {j : R₃ →+* R₄}
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    {B : GL n R₂} {C : GL n R₃}
    (hBC : Units.map (f'.mapMatrix (m := n) : Matrix n n R₂ →* Matrix n n R₄) B =
      Units.map (j.mapMatrix (m := n) : Matrix n n R₃ →* Matrix n n R₄) C) :
    ∃! A : GL n R₁, Units.map (i.mapMatrix (m := n) : Matrix n n R₁ →* Matrix n n R₂) A = B ∧
      Units.map (f.mapMatrix (m := n) : Matrix n n R₁ →* Matrix n n R₃) A = C := by
  have hB : B.val.map f' = C.val.map j := by simpa using congrArg Units.val hBC
  have hB' : (B⁻¹).val.map f' = (C⁻¹).val.map j := by
    simpa using congrArg (fun U ↦ (U⁻¹).val) hBC
  obtain ⟨A, hA, huniq⟩ := Matrix.existsUnique_map_eq_and_map_eq hcart hB
  obtain ⟨A', hA', -⟩ := Matrix.existsUnique_map_eq_and_map_eq hcart hB'
  have hone := Matrix.existsUnique_map_eq_and_map_eq (X := (1 : Matrix n n R₂)) (Y := 1) hcart
    (by simp)
  have h₁ : A * A' = 1 := hone.unique
    ⟨by rw [Matrix.map_mul, hA.1, hA'.1, Units.mul_inv],
      by rw [Matrix.map_mul, hA.2, hA'.2, Units.mul_inv]⟩ ⟨by simp, by simp⟩
  have h₂ : A' * A = 1 := hone.unique
    ⟨by rw [Matrix.map_mul, hA.1, hA'.1, Units.inv_mul],
      by rw [Matrix.map_mul, hA.2, hA'.2, Units.inv_mul]⟩ ⟨by simp, by simp⟩
  refine ⟨⟨A, A', h₁, h₂⟩, ⟨Units.ext (by simpa using hA.1), Units.ext (by simpa using hA.2)⟩,
    fun D hD ↦ Units.ext (huniq D ⟨?_, ?_⟩)⟩
  · simpa using congrArg Units.val hD.1
  · simpa using congrArg Units.val hD.2

/-- **Gluing invertible matrices over a fibre-product square of commutative rings**, in terms of
`Matrix.GeneralLinearGroup.map`. -/
theorem existsUnique_map_eq_and_map_eq [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
    {i : R₁ →+* R₂} {f' : R₂ →+* R₄} {f : R₁ →+* R₃} {j : R₃ →+* R₄}
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    {B : GL n R₂} {C : GL n R₃} (hBC : map f' B = map j C) :
    ∃! A : GL n R₁, map i A = B ∧ map f A = C := by
  simp only [map_eq_unitsMap] at hBC ⊢
  exact existsUnique_unitsMap_eq_and_unitsMap_eq hcart hBC

end Matrix.GeneralLinearGroup

namespace AlgHom

section Glue

variable {R A B C n : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [Semiring C] [Algebra R C] [Fintype n] [DecidableEq n] (f : A →ₐ[R] C) (g : B →ₐ[R] C)

/-- The invertible matrix over the algebra pullback glued from a compatible pair `(u₁, u₂)`, by
`RingHom.pullbackGLEquiv` followed by `AlgHom.pullbackRingEquiv`, projects to `u₁`. -/
theorem map_pullbackFst_map_pullbackRingEquiv_pullbackGLEquiv_symm
    (v : ((Units.map ((f : A →+* C).mapMatrix (m := n) : Matrix n n A →* Matrix n n C)).comp
          (MonoidHom.fst (GL n A) (GL n B))).eqLocus
        ((Units.map ((g : B →+* C).mapMatrix (m := n) : Matrix n n B →* Matrix n n C)).comp
          (MonoidHom.snd (GL n A) (GL n B)))) :
    GeneralLinearGroup.map (f.pullbackFst g : f.pullback g →+* A)
        (GeneralLinearGroup.map (f.pullbackRingEquiv g : _ →+* f.pullback g)
          (((f : A →+* C).pullbackGLEquiv (g : B →+* C) n).symm v)) = v.val.1 := by
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    pullbackFst_comp_pullbackRingEquiv, GeneralLinearGroup.map_eq_unitsMap,
    RingHom.unitsMap_pullbackFst_pullbackGLEquiv_symm]

/-- The invertible matrix over the algebra pullback glued from a compatible pair `(u₁, u₂)`, by
`RingHom.pullbackGLEquiv` followed by `AlgHom.pullbackRingEquiv`, projects to `u₂`. -/
theorem map_pullbackSnd_map_pullbackRingEquiv_pullbackGLEquiv_symm
    (v : ((Units.map ((f : A →+* C).mapMatrix (m := n) : Matrix n n A →* Matrix n n C)).comp
          (MonoidHom.fst (GL n A) (GL n B))).eqLocus
        ((Units.map ((g : B →+* C).mapMatrix (m := n) : Matrix n n B →* Matrix n n C)).comp
          (MonoidHom.snd (GL n A) (GL n B)))) :
    GeneralLinearGroup.map (f.pullbackSnd g : f.pullback g →+* B)
        (GeneralLinearGroup.map (f.pullbackRingEquiv g : _ →+* f.pullback g)
          (((f : A →+* C).pullbackGLEquiv (g : B →+* C) n).symm v)) = v.val.2 := by
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    pullbackSnd_comp_pullbackRingEquiv, GeneralLinearGroup.map_eq_unitsMap,
    RingHom.unitsMap_pullbackSnd_pullbackGLEquiv_symm]

end Glue

/-- Compatible invertible matrices glue over an algebra pullback. Neither algebra map needs
to be surjective. -/
theorem exists_generalLinearGroup_map_pullback_eq {R A B C n : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    [Fintype n] [DecidableEq n] (f : A →ₐ[R] C) (g : B →ₐ[R] C) {a : GL n A} {b : GL n B}
    (hab : GeneralLinearGroup.map (f : A →+* C) a = GeneralLinearGroup.map (g : B →+* C) b) :
    ∃ c : GL n (f.pullback g),
      GeneralLinearGroup.map (f.pullbackFst g : f.pullback g →+* A) c = a ∧
      GeneralLinearGroup.map (f.pullbackSnd g : f.pullback g →+* B) c = b := by
  let v : ((Units.map ((f : A →+* C).mapMatrix (m := n) : Matrix n n A →* Matrix n n C)).comp
        (MonoidHom.fst (GL n A) (GL n B))).eqLocus
      ((Units.map ((g : B →+* C).mapMatrix (m := n) : Matrix n n B →* Matrix n n C)).comp
        (MonoidHom.snd (GL n A) (GL n B))) := ⟨(a, b), by
    rw [MonoidHom.mem_eqLocus]
    simpa only [MonoidHom.comp_apply, MonoidHom.fst_apply, MonoidHom.snd_apply,
      GeneralLinearGroup.map_eq_unitsMap] using hab⟩
  exact ⟨_, map_pullbackFst_map_pullbackRingEquiv_pullbackGLEquiv_symm f g v,
    map_pullbackSnd_map_pullbackRingEquiv_pullbackGLEquiv_symm f g v⟩

end AlgHom

/-! ## Invertible matrices over the double of a ring -/

/-- An invertible matrix congruent to the identity modulo `I` lifts to an invertible matrix over
the double of `R` along `I` whose two projections are the matrix and the identity, over any ring. -/
theorem TauCeti.exists_unitsMap_doubleFst_eq_and_unitsMap_doubleSnd_eq_one {n R : Type*}
    [Fintype n] [DecidableEq n] [Ring R] {I : TwoSidedIdeal R} {g : GL n R}
    (hg : g ∈ congruenceSubgroupGL n I) :
    ∃ G : GL n I.double, Units.map I.doubleFst.mapMatrix.toMonoidHom G = g ∧
      Units.map I.doubleSnd.mapMatrix.toMonoidHom G = 1 := by
  let q := TwoSidedIdeal.Quotient.mkRingHom I
  have hq : Units.map (q.mapMatrix (m := n)).toMonoidHom g = 1 :=
    MonoidHom.mem_ker.1 <| q.mem_ker_unitsMap_mapMatrix_iff.2 fun i j ↦ by
      simpa [q, TwoSidedIdeal.mem_ker, TwoSidedIdeal.Quotient.eq_zero_iff_mem, -map_sub] using
        mem_congruenceSubgroupGL_iff.1 hg i j
  -- The double is the fibre product of two copies of `q`, over which `g` and `1` glue.
  have hD : q.pullback q = I.double := by
    ext p
    simp [q, TwoSidedIdeal.Quotient.eq]
  obtain ⟨G, hG⟩ := (q.pullbackGLEquiv q n).surjective ⟨(g, 1), by simpa using hq⟩
  have h₁ := q.coe_pullbackGLEquiv_apply_fst q G
  have h₂ := q.coe_pullbackGLEquiv_apply_snd q G
  rw [hG] at h₁ h₂
  refine ⟨Units.map ((RingEquiv.subringCongr hD).toRingHom.mapMatrix (m := n)).toMonoidHom G,
    .trans ?_ h₁.symm, .trans ?_ h₂.symm⟩ <;>
    ext <;> simp

/-! ## The Mayer–Vietoris sequence of algebraic `K₁` -/

namespace TauCeti.AlgebraicK1

variable {A₁ A₂ Q : Type*} [Ring A₁] [Ring A₂] [Ring Q] (π₁ : A₁ →+* Q) (π₂ : A₂ →+* Q)

/-- The square of algebraic `K₁` groups induced by the fibre product square of rings commutes:
`K₁(π₁) ∘ K₁(p₁) = K₁(π₂) ∘ K₁(p₂)` on `K₁(A₁ ×_Q A₂)`. -/
theorem map_pullback_comm_sq :
    (map π₁).comp (map (π₁.pullbackFst π₂)) = (map π₂).comp (map (π₁.pullbackSnd π₂)) := by
  rw [← map_comp, ← map_comp, RingHom.pullback_comm_sq]

/-- Two invertible matrices over `A₁` and `A₂` of the same size whose images over `Q` agree
define a pair of classes coming from `K₁(A₁ ×_Q A₂)`. -/
private theorem mk_prod_mk_mem_range {k : ℕ} {u : GL (Fin k) A₁} {v : GL (Fin k) A₂}
    (h : Units.map (π₁.mapMatrix (m := Fin k)).toMonoidHom u =
      Units.map (π₂.mapMatrix (m := Fin k)).toMonoidHom v) :
    (mk A₁ k u, mk A₂ k v) ∈
      ((map (π₁.pullbackFst π₂)).prod (map (π₁.pullbackSnd π₂))).range := by
  refine ⟨mk _ k ((π₁.pullbackGLEquiv π₂ (Fin k)).symm ⟨(u, v), h⟩), ?_⟩
  simp

/-- **Exactness of the Mayer–Vietoris sequence of algebraic `K₁` at `K₁(A₁) × K₁(A₂)`.** For ring
homomorphisms `π₁ : A₁ →+* Q` and `π₂ : A₂ →+* Q`, at least one of which is surjective, a pair of
classes `(x, y)` with `K₁(π₁) x = K₁(π₂) y` is `(K₁(p₁) z, K₁(p₂) z)` for some class `z` of the
fibre product `A₁ ×_Q A₂`, where `p₁` and `p₂` are its two projections; and conversely. In the
multiplicative notation of `TauCeti.AlgebraicK1`, the kernel of `(x, y) ↦ K₁(π₁) x / K₁(π₂) y` is
the range of `z ↦ (K₁(p₁) z, K₁(p₂) z)`. -/
theorem mayerVietoris_exact (h : Function.Surjective π₁ ∨ Function.Surjective π₂) :
    ((map π₁).comp (MonoidHom.fst _ _) / (map π₂).comp (MonoidHom.snd _ _)).ker =
      ((map (π₁.pullbackFst π₂)).prod (map (π₁.pullbackSnd π₂))).range := by
  refine le_antisymm ?_ ?_
  · rintro ⟨x, y⟩ hxy
    rw [MonoidHom.mem_ker, div_apply, div_eq_one] at hxy
    -- Represent `x` and `y` by invertible matrices of a common size `m`.
    obtain ⟨m₁, u₀, rfl⟩ := exists_mk x
    obtain ⟨m₂, v₀, rfl⟩ := exists_mk y
    rw [← mk_stabilizeGL (le_max_left m₁ m₂) u₀, ← mk_stabilizeGL (le_max_right m₁ m₂) v₀] at hxy ⊢
    generalize stabilizeGL A₁ (le_max_left m₁ m₂) u₀ = u at hxy ⊢
    generalize stabilizeGL A₂ (le_max_right m₁ m₂) v₀ = v at hxy ⊢
    -- Over `Q`, the two images differ by an elementary matrix after stabilizing to size `k`.
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
      map_mk, mk_eq_mk_iff] at hxy
    obtain ⟨k, hk, he⟩ := hxy
    rw [← mk_stabilizeGL hk u, ← mk_stabilizeGL hk v]
    rw [map_mul, map_inv, stabilizeGL_map, stabilizeGL_map] at he
    -- Lift the elementary matrix along the surjective leg and correct that leg's matrix by it.
    rcases h with h₁ | h₂
    · obtain ⟨e, he₁, hπe⟩ :=
        π₁.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq h₁ he
      have hmem := mk_prod_mk_mem_range π₁ π₂ (u := stabilizeGL A₁ hk u * e)
        (v := stabilizeGL A₂ hk v) (by rw [map_mul, hπe, mul_inv_cancel_left])
      rwa [map_mul, elementarySubgroup_le_ker_mk k he₁, mul_one] at hmem
    · obtain ⟨e, he₂, hπe⟩ :=
        π₂.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq h₂ (inv_mem he)
      have hmem := mk_prod_mk_mem_range π₁ π₂ (u := stabilizeGL A₁ hk u)
        (v := stabilizeGL A₂ hk v * e) (by rw [map_mul, hπe, _root_.mul_inv_rev, inv_inv,
          mul_inv_cancel_left])
      rwa [map_mul, elementarySubgroup_le_ker_mk k he₂, mul_one] at hmem
  · rintro _ ⟨z, rfl⟩
    rw [MonoidHom.mem_ker, div_apply, div_eq_one]
    exact DFunLike.congr_fun (map_pullback_comm_sq π₁ π₂) z

end TauCeti.AlgebraicK1
