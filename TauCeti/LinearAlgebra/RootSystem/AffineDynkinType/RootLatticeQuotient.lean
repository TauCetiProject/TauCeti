/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Deletion

/-!
# The quotient of the affine root lattice by the null root

For an affine simply-laced diagram `t` with marks `δ`, affine node `a` and Bourbaki relabelling
`b = t.bourbakiNode` of the remaining nodes, the map

```text
x ↦ (i ↦ x (b i) - x a · δ (b i)),   R^(nodes of t) → R^(nodes of t.finiteType),
```

first subtracts the multiple of `δ` that makes `x` vanish at the affine node and then reads off the
remaining coordinates in the numbering of the finite type. Since `δ a = 1`, it kills `δ`, and for a
valid type it is the quotient by the line `R δ`: it is onto, with kernel `R δ`, and a section is
extension by zero at the affine node. Because `δ` is a null vector of the generalized Cartan matrix
`C` and the principal submatrix of `C` away from the affine node is the finite Cartan matrix, the
map carries the affine form `xᵀ C y` to the finite Cartan form of the images.

Over `ℤ` this identifies the quotient of the affine root lattice `ℤ^(nodes of t)` by the null root
`ℤ δ` with the finite root lattice of `t.finiteType`, together with its Cartan form. The map sends
each simple root `α_(b i)` to the finite simple root `α_i` and the affine simple root `α_a` to
minus the highest root `θ = Σ_i δ (b i) α_i`. For a finite subgroup of `SL₂(ℂ)` whose simple
representations are labelled by the nodes of `t`, composing with the coordinates of the
representation ring in the basis of simples identifies the quotient of the representation ring by
the class of the regular representation with the finite root lattice.

The map is defined over an arbitrary ring `R`: over `ℚ` it induces, on the quotient by the radical
`ℚ δ`, the isomorphism underlying `TauCeti.AffineDynkinType.radicalQuotientIsometry`.

## Main definitions

* `TauCeti.AffineDynkinType.rootLatticeQuotientMap`: the map above, `R`-linear.

## Main results

* `TauCeti.AffineDynkinType.rootLatticeQuotientMap_surjective`: it is onto for a valid type.
* `TauCeti.AffineDynkinType.ker_rootLatticeQuotientMap`: for a valid type its kernel is the line
  spanned by the marks; over `ℤ`,
  `TauCeti.AffineDynkinType.rootLatticeQuotientMap_int_eq_zero_iff` states it with
  `AddSubgroup.zmultiples`.
* `TauCeti.AffineDynkinType.rootLatticeQuotientMap_dotProduct_cartanMatrix_map_mulVec`: for a
  valid type it carries the affine form to the finite Cartan form; over `ℤ`,
  `TauCeti.AffineDynkinType.rootLatticeQuotientMap_dotProduct_cartanMatrix_mulVec` states it
  without casts.
* `TauCeti.AffineDynkinType.extend_dotProduct_cartanMatrix_map_mulVec_extend`: the same statement
  for the section, extension by zero at the affine node.
* `TauCeti.AffineDynkinType.rootLatticeQuotientMap_single_bourbakiNode` and
  `TauCeti.AffineDynkinType.rootLatticeQuotientMap_single_affineNode`: the images of the simple
  roots.

## References

* V. Kac, *Infinite dimensional Lie algebras*, 3rd ed., §6.2 and §6.4, for the affine root
  lattice, the null root and the finite root lattice it extends.
* R. Steinberg, *Finite subgroups of SU₂, Dynkin diagrams and affine Coxeter elements*, Pacific J.
  Math. 118 (1985), 587–598, §1, for the quotient of the representation ring by the regular
  representation.
-/

public section

namespace TauCeti

open Matrix

namespace AffineDynkinType

variable (R : Type*) (t : AffineDynkinType)

section Zero

variable [Zero R] {R t}

/-- A vector extended by zero along the Bourbaki relabelling vanishes at the affine node. -/
@[simp]
theorem extend_bourbakiNode_apply_affineNode (ht : t.Valid) (v : Fin t.finiteType.rank → R) :
    Function.extend t.bourbakiNode v 0 t.affineNode = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ bourbakiNode_ne_affineNode ht i hi

end Zero

section NonAssocRing

variable [NonAssocRing R] {R t}

/-- **Extension by zero at the affine node carries the finite Cartan form to the affine form**: the
affine form of two vectors extended by zero along the Bourbaki relabelling is the finite Cartan
form of the vectors, for a valid type. -/
theorem extend_dotProduct_cartanMatrix_map_mulVec_extend (ht : t.Valid)
    (u v : Fin t.finiteType.rank → R) :
    Function.extend t.bourbakiNode u 0 ⬝ᵥ
        (t.cartanMatrix.map (Int.cast : ℤ → R) *ᵥ Function.extend t.bourbakiNode v 0) =
      u ⬝ᵥ (t.finiteType.cartanMatrix.map (Int.cast : ℤ → R) *ᵥ v) := by
  rw [extend_zero_dotProduct (bourbakiNode_injective ht),
    mulVec_extend_zero (bourbakiNode_injective ht), ← cartanMatrix_submatrix_bourbakiNode ht,
    submatrix_map]
  -- Both vectors are `i ↦ ∑ j, C (b i) (b j) * v j`, by the definitions of `mulVec` and
  -- `submatrix`; Mathlib states this reindexing only for equivalences (`submatrix_mulVec_equiv`).
  congr 1

end NonAssocRing

section Ring

variable [Ring R]

/-- The **quotient of the affine root lattice by the null root**, in coordinates: the `R`-linear
map `R^(nodes of t) → R^(nodes of t.finiteType)` sending `x` to `x - x₀ δ` read at the nodes other
than the affine node, in the Bourbaki numbering `TauCeti.AffineDynkinType.bourbakiNode`, where `x₀`
is the coordinate of `x` at `TauCeti.AffineDynkinType.affineNode` and `δ` the marks
(`TauCeti.AffineDynkinType.rootLatticeQuotientMap_apply`). For a valid type it is onto with kernel
`R δ` and carries the affine form to the finite Cartan form. -/
def rootLatticeQuotientMap : (Fin t.nodes → R) →ₗ[R] (Fin t.finiteType.rank → R) :=
  LinearMap.funLeft R R t.bourbakiNode ∘ₗ
    (LinearMap.id - (LinearMap.proj t.affineNode).smulRight (fun k ↦ (t.marks k : R)))

variable {R t}

@[simp]
theorem rootLatticeQuotientMap_apply (x : Fin t.nodes → R) (i : Fin t.finiteType.rank) :
    t.rootLatticeQuotientMap R x i =
      x (t.bourbakiNode i) - x t.affineNode * t.marks (t.bourbakiNode i) := by
  simp [rootLatticeQuotientMap]

/-- **The null root is killed**: the marks, which are `1` at the affine node, map to zero. -/
@[simp]
theorem rootLatticeQuotientMap_marks :
    t.rootLatticeQuotientMap R (fun k ↦ (t.marks k : R)) = 0 := by
  funext i
  simp

/-- **The quotient map commutes with change of rings**: applying a ring homomorphism `f`
coordinatewise before or after the quotient map gives the same vector. -/
theorem rootLatticeQuotientMap_comp {S : Type*} [Ring S] (f : R →+* S) (x : Fin t.nodes → R) :
    t.rootLatticeQuotientMap S (f ∘ x) = f ∘ t.rootLatticeQuotientMap R x := by
  funext i
  simp

/-- **Extension by zero at the affine node is a section**: extending a vector by zero along the
Bourbaki relabelling and taking the quotient gives the vector back. -/
@[simp]
theorem rootLatticeQuotientMap_extend (ht : t.Valid) (v : Fin t.finiteType.rank → R) :
    t.rootLatticeQuotientMap R (Function.extend t.bourbakiNode v 0) = v := by
  funext i
  rw [rootLatticeQuotientMap_apply, extend_bourbakiNode_apply_affineNode ht, zero_mul, sub_zero,
    (bourbakiNode_injective ht).extend_apply]

/-- Every vector is its affine coordinate times the marks plus the extension by zero of its image,
the decomposition `R^(nodes of t) = R δ ⊕ R^(nodes of t.finiteType)`. -/
theorem extend_rootLatticeQuotientMap (ht : t.Valid) (x : Fin t.nodes → R) :
    Function.extend t.bourbakiNode (t.rootLatticeQuotientMap R x) 0 =
      x - x t.affineNode • (fun k ↦ (t.marks k : R)) := by
  funext k
  by_cases hk : k = t.affineNode
  · subst hk
    simp [ht]
  · obtain ⟨i, rfl⟩ := exists_bourbakiNode_eq ht hk
    rw [(bourbakiNode_injective ht).extend_apply, rootLatticeQuotientMap_apply]
    simp

/-- **The quotient map is onto** for a valid type. -/
theorem rootLatticeQuotientMap_surjective (ht : t.Valid) :
    Function.Surjective (t.rootLatticeQuotientMap R) :=
  fun v ↦ ⟨_, rootLatticeQuotientMap_extend ht v⟩

/-- **The kernel of the quotient map is the line spanned by the null root** for a valid type. -/
theorem ker_rootLatticeQuotientMap (ht : t.Valid) :
    LinearMap.ker (t.rootLatticeQuotientMap R) = R ∙ (fun k ↦ (t.marks k : R)) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x t.affineNode, ?_⟩, ?_⟩
  · have h := extend_rootLatticeQuotientMap ht x
    rw [hx, Function.extend_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  · rintro ⟨c, rfl⟩
    rw [map_smul, rootLatticeQuotientMap_marks, smul_zero]

/-- The quotient map sends the simple root at the node `bourbakiNode i` to the finite simple root
at `i`, for a valid type. -/
@[simp]
theorem rootLatticeQuotientMap_single_bourbakiNode (ht : t.Valid) (i : Fin t.finiteType.rank)
    (c : R) : t.rootLatticeQuotientMap R (Pi.single (t.bourbakiNode i) c) = Pi.single i c := by
  funext j
  simp [Pi.single_apply, (bourbakiNode_injective ht).eq_iff,
    (bourbakiNode_ne_affineNode ht i).symm]

/-- The quotient map sends the affine simple root to minus the highest root: the coefficient of the
finite simple root at `i` is minus the mark of `bourbakiNode i`, for a valid type. -/
@[simp]
theorem rootLatticeQuotientMap_single_affineNode (ht : t.Valid) (c : R) :
    t.rootLatticeQuotientMap R (Pi.single t.affineNode c) =
      -(c • fun i ↦ (t.marks (t.bourbakiNode i) : R)) := by
  funext i
  simp [bourbakiNode_ne_affineNode ht i]

/-- **The quotient map carries the affine form to the finite Cartan form**: for a valid type and
all `x, y`, `xᵀ C y` is the finite Cartan form of the images of `x` and `y`. This holds because the
marks are a null vector of the symmetric matrix `C`, and `C` restricts to the finite Cartan matrix
away from the affine node. -/
theorem rootLatticeQuotientMap_dotProduct_cartanMatrix_map_mulVec (ht : t.Valid)
    (x y : Fin t.nodes → R) :
    t.rootLatticeQuotientMap R x ⬝ᵥ
        (t.finiteType.cartanMatrix.map (Int.cast : ℤ → R) *ᵥ t.rootLatticeQuotientMap R y) =
      x ⬝ᵥ (t.cartanMatrix.map (Int.cast : ℤ → R) *ᵥ y) := by
  set C := t.cartanMatrix.map (Int.cast : ℤ → R)
  set δ : Fin t.nodes → R := fun k ↦ (t.marks k : R)
  -- The entries of `C` and `δ` are integers, so they commute with every scalar `c`.
  have hC (c : R) : C *ᵥ (c • δ) = 0 := by
    funext i
    have h := congrFun (cartanMatrix_map_mulVec_marks_eq_zero (R := R) ht) i
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    simp only [C, δ, map_apply, ← (Int.cast_commute _ c).eq, ← mul_assoc, ← Finset.sum_mul, h,
      zero_mul]
  have hCT : δ ᵥ* C = 0 := by
    funext j
    have h := RingHom.map_vecMul (Int.castRingHom R) t.cartanMatrix t.marks j
    rw [← mulVec_transpose, t.isSymm_cartanMatrix.eq, cartanMatrix_mulVec_marks_eq_zero ht] at h
    simpa [Function.comp_def] using h.symm
  -- Split each vector as its affine coordinate times `δ` plus its image extended by zero.
  have hdec (z : Fin t.nodes → R) :
      z = z t.affineNode • δ + Function.extend t.bourbakiNode (t.rootLatticeQuotientMap R z) 0 := by
    rw [extend_rootLatticeQuotientMap ht, add_sub_cancel]
  conv_rhs => rw [hdec x, hdec y]
  rw [mulVec_add, hC, zero_add, add_dotProduct, smul_dotProduct,
    dotProduct_mulVec δ C, hCT, zero_dotProduct, smul_zero, zero_add,
    extend_dotProduct_cartanMatrix_map_mulVec_extend ht]

end Ring

/-! ### The integral root lattice -/

variable {t}

/-- **The kernel of the integral quotient map is `ℤ δ`**: an integer vector maps to zero exactly
when it is an integer multiple of the marks, for a valid type. -/
theorem rootLatticeQuotientMap_int_eq_zero_iff (ht : t.Valid) {x : Fin t.nodes → ℤ} :
    t.rootLatticeQuotientMap ℤ x = 0 ↔ x ∈ AddSubgroup.zmultiples t.marks := by
  rw [← LinearMap.mem_ker, ker_rootLatticeQuotientMap ht, Submodule.mem_span_singleton,
    AddSubgroup.mem_zmultiples_iff]
  simp only [Int.cast_id]

/-- **The integral quotient map carries the affine form to the finite Cartan form**, for a valid
type: `xᵀ C y` is the finite Cartan form of the images of `x` and `y` in the finite root lattice. -/
theorem rootLatticeQuotientMap_dotProduct_cartanMatrix_mulVec (ht : t.Valid)
    (x y : Fin t.nodes → ℤ) :
    t.rootLatticeQuotientMap ℤ x ⬝ᵥ (t.finiteType.cartanMatrix *ᵥ t.rootLatticeQuotientMap ℤ y) =
      x ⬝ᵥ (t.cartanMatrix *ᵥ y) := by
  have hmap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : M.map (Int.cast : ℤ → ℤ) = M :=
    ext fun _ _ ↦ Int.cast_id
  simpa only [hmap] using rootLatticeQuotientMap_dotProduct_cartanMatrix_map_mulVec ht x y

end AffineDynkinType

end TauCeti
