/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Equiv
import TauCeti.Data.Fin.Sum

/-!
# Regular toric cones and regular fans

A toric cone is *regular*, or smooth, when its primitive ray generators can be completed to a
single integral basis of the lattice. This is the combinatorial condition under which the affine
chart of the cone is a mixed chart `ℂ ^ k × (ℂ ^ *) ^ (n - k)` rather than a singular affine toric
variety, so it is the hypothesis carried by the downstream mixed-chart and complex-manifold
constructions.

Regularity is defined here as the conjunction of `TauCeti.Toric.IsToricCone` with the existence of
an *extending basis*: an integral basis `b` of the lattice together with an injection `r` of the
rays of the cone into the basis indices such that `b (r ρ)` is the primitive generator of the ray
`ρ`. The toric-cone hypothesis separately enforces lattice rationality, salience, and finite
generation; the basis condition alone would be vacuous whenever the cone's `ToricRay` type is
empty.

Two extending bases of the same cone cannot differ at the ray indices, because a ray of a toric
cone in an integral lattice has only one primitive generator. This pins the block form of the
transition matrix between two extending bases: every ray column is a standard column supported at
the matching ray row, so splitting the index set of each basis into its rays and a common
complement, compatibly with the two ray indexings, the matrix is `[[1, B], [0, D]]` with `D`
unimodular. The affine analytic charts use exactly this shape: by
`TauCeti.Toric.mixedMonomialMap_ofTorusBlock_coneChartAmbient`, changing the extending basis keeps
the boundary coordinates, twists them by `B`, and acts on the torus coordinates by `D`.

## Main declarations

* `TauCeti.Toric.IsExtendingBasis`: an integral basis whose vectors at the ray indices are the
  primitive ray generators.
* `TauCeti.Toric.IsRegularCone`: a toric cone admitting an extending basis.
* `TauCeti.Toric.isRegularCone_bot`: the zero cone, whose affine chart is the dense torus, is
  regular.
* `TauCeti.Toric.isRegularCone_hull_singleton` and `TauCeti.Toric.isRegularCone_rayCone`: the
  cone spanned by a primitive lattice vector, whose affine chart is the mixed chart
  `ℂ × (ℂ ^ *) ^ (n - 1)` with a single boundary coordinate, is regular.
* `TauCeti.Toric.IsRegularCone.of_isFaceOf` and `TauCeti.Toric.IsRegularCone.face`: a face of a
  regular cone is regular. Since the pairwise intersections of the cones of a fan are faces, this
  also makes the overlaps of the affine charts of a regular fan regular.
* `TauCeti.Toric.IsRegularCone.prod`: a product of regular cones is regular for the product lattice
  map.
* `TauCeti.Toric.IsRegularCone.card_toricRay_le_finrank`: a regular cone has at most as many rays
  as the rank of the lattice, which is the count that gives the dimensions of its mixed chart.
* `TauCeti.Toric.IsRegularCone.exists_basis_sum`: an extending basis indexed by the rays followed
  by a finite complementary type, as required by regular affine coordinates.
* `TauCeti.Toric.IsExtendingBasis.basis_apply_eq`,
  `TauCeti.Toric.IsExtendingBasis.repr_basis_apply` and
  `TauCeti.Toric.IsExtendingBasis.toMatrix_apply`: the salient ray columns of the transition matrix
  relating two extending bases.
* `TauCeti.Toric.isUnit_det_toMatrix_submatrix_inr`: for two bases indexed by a splitting of the
  index set into the rays of the cone and a common complement, both extending the primitive ray
  generators, the complementary block of the transition matrix is unimodular.
* `TauCeti.Toric.IsExtendingBasis.isUnit_det_toMatrix_compl` and
  `TauCeti.Toric.IsExtendingBasis.exists_isUnit_det_toMatrix_compl`: the complementary block of
  that transition matrix is unimodular, for compatible splittings of the two index sets into the
  rays and a common complement, and such a splitting exists.
* `TauCeti.Toric.Fan.IsRegular`: a fan all of whose cones are regular, together with the
  regularity of the fan of a regular cone and of subfans.

## Implementation notes

`TauCeti.Toric.IsRegularCone` extends `TauCeti.Toric.IsToricCone`, so lattice rationality,
salience and finite generation of a regular cone are reached by dot notation through the parent
structure rather than by forwarding lemmas.

The index type of an extending basis is `Fin n` for an unconstrained `n` rather than
`Fin (Module.finrank ℤ N)`. The two are interchangeable, since `Module.finrank_eq_card_basis`
identifies `n` with the rank and `TauCeti.Toric.IsRegularCone.exists_basis_finrank` produces the
second form on demand, but the unconstrained index avoids transporting a basis along an equality
of natural numbers every time one is built.

## References

The mathematics is §1.2 and Proposition 1.2.16 of W. Fulton, *Introduction to Toric Varieties*,
and §§1.2 and 1.3 of D. Cox, J. Little and H. Schenck, *Toric Varieties*, where a regular cone is
called smooth.
-/

public section

namespace TauCeti.Toric

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V]
  [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}
  {σ τ : PointedCone ℝ V}

/-! ### Extending bases -/

/-- An integral basis `b` of `N` *extends the primitive ray generators* of a cone `σ` along an
injection `r` of the rays of `σ` into the basis indices when the basis vector `b (r ρ)` is the
primitive generator of the ray `ρ`. -/
structure IsExtendingBasis (i : N →+ V) {σ : PointedCone ℝ V} {n : ℕ}
    (b : Module.Basis (Fin n) ℤ N) (r : ToricRay σ ↪ Fin n) : Prop where
  /-- The basis vector indexed by a ray is the primitive generator of that ray. -/
  isPrimitiveGenerator_apply : ∀ ρ : ToricRay σ, IsPrimitiveGenerator i ρ (b (r ρ))

/-! ### Regular cones -/

/-- A toric cone is *regular*, or smooth, when some integral basis of the lattice extends its
primitive ray generators. The toric-cone hypothesis is part of the definition: it enforces
lattice rationality, salience, and finite generation, while the basis condition alone would be
vacuous for any cone whose `ToricRay` type is empty. -/
structure IsRegularCone (i : N →+ V) (σ : PointedCone ℝ V) : Prop extends IsToricCone i σ where
  /-- Some integral basis extends the primitive ray generators of the cone. -/
  exists_basis : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℤ N) (r : ToricRay σ ↪ Fin n),
    IsExtendingBasis i b r

namespace IsRegularCone

/-- The rays of a regular cone can be indexed inside a basis of rank-many indices. -/
theorem exists_basis_finrank (h : IsRegularCone i σ) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ N)
      (r : ToricRay σ ↪ Fin (Module.finrank ℤ N)), IsExtendingBasis i b r := by
  obtain ⟨n, b, r, hb⟩ := h.exists_basis
  have hn : Module.finrank ℤ N = n := by simpa using Module.finrank_eq_card_basis b
  exact hn ▸ ⟨b, r, hb⟩

/-- A regular cone has at most as many rays as the rank of the lattice: an extending basis indexes
its rays injectively. This ray count is what fixes the two dimensions of the mixed chart
`ℂ ^ k × (ℂ ^ *) ^ (n - k)`; reading it as the dimension of the cone needs the simpliciality of a
regular cone, which is not proved here. -/
theorem card_toricRay_le_finrank (h : IsRegularCone i σ) :
    Nat.card (ToricRay σ) ≤ Module.finrank ℤ N := by
  obtain ⟨b, r, -⟩ := h.exists_basis_finrank
  simpa using Nat.card_le_card_of_injective r r.injective

end IsRegularCone

/-! ### Equivalences -/

namespace IsRegularCone

/-- Regularity is preserved when a cone is transported along compatible equivalences of its
integral lattice and ambient real vector space. -/
theorem map_equiv {f : N ≃+ N'} {e : V ≃ₗ[ℝ] V'} (hfe : ∀ n, e (i n) = i' (f n))
    (h : IsRegularCone i σ) :
    IsRegularCone i' (PointedCone.map (e : V →ₗ[ℝ] V') σ) := by
  let rayEquiv := ToricRay.mapLinearEquiv (σ := σ) e
  obtain ⟨n, b, r, hb⟩ := h.exists_basis
  refine ⟨(isToricCone_map_equiv_iff hfe).2 h.toIsToricCone, n,
    b.map f.toIntLinearEquiv, rayEquiv.symm.toEmbedding.trans r, ⟨fun ρ ↦ ?_⟩⟩
  have hp := (hb.isPrimitiveGenerator_apply (rayEquiv.symm ρ)).map_equiv hfe
  have hray : (rayEquiv.symm ρ).map e = ρ := by
    calc
      (rayEquiv.symm ρ).map e =
          ToricRay.mapLinearEquiv (σ := σ) e (rayEquiv.symm ρ) :=
        (ToricRay.mapLinearEquiv_apply e _).symm
      _ = ρ := rayEquiv.apply_symm_apply ρ
  convert hp using 1
  · exact hray.symm
  · simp

end IsRegularCone

/-- Regularity of a cone is invariant under compatible equivalences of its integral lattice and
ambient real vector space. -/
theorem isRegularCone_map_equiv_iff {f : N ≃+ N'} {e : V ≃ₗ[ℝ] V'}
    (hfe : ∀ n, e (i n) = i' (f n)) :
    IsRegularCone i' (PointedCone.map (e : V →ₗ[ℝ] V') σ) ↔ IsRegularCone i σ := by
  refine ⟨fun h ↦ ?_, IsRegularCone.map_equiv hfe⟩
  have hsymm : ∀ n', e.symm (i' n') = i (f.symm n') := fun n' ↦ by
    simpa using (congrArg e.symm (hfe (f.symm n'))).symm
  have hback := h.map_equiv hsymm
  have hcomp : (e.symm : V' →ₗ[ℝ] V).comp (e : V →ₗ[ℝ] V') = LinearMap.id := by
    ext x
    simp
  simpa only [PointedCone.map_map, hcomp, PointedCone.map_id] using hback

/-! ### The zero cone and the cone of a ray -/

/-- The zero cone is regular. Its affine chart is the dense torus of the lattice, which is
therefore a smooth chart of every toric variety built from a nonempty fan. -/
@[simp]
theorem isRegularCone_bot (hi : IsIntegralLattice i) :
    IsRegularCone i (⊥ : PointedCone ℝ V) := by
  have _ := hi.free
  have _ := hi.finite
  exact ⟨isToricCone_bot i, Module.finrank ℤ N, Module.finBasis ℤ N,
    Function.Embedding.ofIsEmpty, ⟨fun ρ ↦ isEmptyElim ρ⟩⟩

/-- The cone spanned by a primitive lattice vector is regular: a primitive vector belongs to an
integral basis, and the cone it spans is its own only ray. Having a single ray, this cone has
exactly one boundary coordinate: its affine chart is `ℂ × (ℂ ^ *) ^ (n - 1)` for `n` the rank of
the lattice, into which the chart of the zero face is the inclusion of the dense torus. -/
@[simp]
theorem isRegularCone_hull_singleton (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    IsRegularCone i (PointedCone.hull ℝ {i v}) := by
  have _ := hi.free
  have _ := hi.finite
  obtain ⟨n, b, j, hbj⟩ := hv.exists_basis
  have hiv : i v ≠ 0 := fun h ↦ hv.ne_zero (hi.injective (by simpa using h))
  have hinj : Function.Injective fun _ : ToricRay (PointedCone.hull ℝ {i v}) ↦ j :=
    fun ρ ρ' _ ↦ by rw [ToricRay.eq_hullSingleton hiv ρ, ToricRay.eq_hullSingleton hiv ρ']
  refine ⟨isToricCone_hull_singleton i v, n, b, ⟨_, hinj⟩, ⟨fun ρ ↦ ?_⟩⟩
  have hmem : i v ∈ ρ :=
    ρ.toPointedCone_eq_of_hull_singleton.ge (PointedCone.subset_hull (Set.mem_singleton (i v)))
  simp only [Function.Embedding.coeFn_mk, hbj]
  exact isPrimitiveGenerator_iff.2 ⟨hmem, hv⟩

/-- The cone spanned by a primitive lattice vector is regular. -/
theorem isRegularCone_rayCone (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    IsRegularCone i (rayCone i v) := by
  rw [rayCone_def]
  exact isRegularCone_hull_singleton hi hv

/-! ### Faces -/

namespace IsRegularCone

/-- A face of a regular cone is regular: its rays are rays of the ambient cone, with the same
primitive generators, so an extending basis of the ambient cone restricts to one of the face. -/
theorem of_isFaceOf (hσ : IsRegularCone i σ) (hτ : τ.IsFaceOf σ) : IsRegularCone i τ := by
  obtain ⟨n, b, r, hb⟩ := hσ.exists_basis
  refine ⟨hσ.toIsToricCone.of_isFaceOf hτ, n, b, (ToricRay.faceEmbedding hτ).trans r,
    ⟨fun ρ ↦ ?_⟩⟩
  exact (isPrimitiveGenerator_faceEmbedding hτ ρ).1 (hb.isPrimitiveGenerator_apply _)

/-- Every element of Mathlib's face lattice of a regular cone is a regular cone. Since the
pairwise intersection of two cones of a fan is a face of each of them, the overlaps of the affine
charts of a regular fan are again charts of regular cones. -/
theorem face (hσ : IsRegularCone i σ) (F : σ.Face) : IsRegularCone i F.toPointedCone :=
  hσ.of_isFaceOf F.isFaceOf

end IsRegularCone

/-! ### Products -/

/-- A product of regular cones is regular for the product lattice map. Every ray of the product is
a ray of one of the two factors, so the product of two extending bases extends the primitive ray
generators of the product cone. -/
theorem IsRegularCone.prod {τ' : PointedCone ℝ V'} (hσ : IsRegularCone i σ)
    (hτ' : IsRegularCone i' τ') : IsRegularCone (i.prodMap i') (σ.prod τ') := by
  obtain ⟨n, b, r, hb⟩ := hσ.exists_basis
  obtain ⟨n', b', r', hb'⟩ := hτ'.exists_basis
  set B := (b.prod b').reindex finSumFinEquiv with hB
  have hBinl : ∀ k : Fin n, B (finSumFinEquiv (Sum.inl k)) = (b k, 0) := fun k ↦ by
    rw [hB, Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
  have hBinr : ∀ k : Fin n', B (finSumFinEquiv (Sum.inr k)) = (0, b' k) := fun k ↦ by
    rw [hB, Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
  refine ⟨hσ.toIsToricCone.prod hτ'.toIsToricCone, n + n', B,
    (ToricRay.prodSplit hσ.salient hτ'.salient).toEmbedding.trans
      ((r.sumMap r').trans finSumFinEquiv.toEmbedding),
    ⟨fun G ↦ ?_⟩⟩
  rcases hG : ToricRay.prodSplit hσ.salient hτ'.salient G with ρ | ρ
  · have hGρ : G = ToricRay.prodInl hτ'.salient ρ := by
      calc
        G = (ToricRay.prodSplit hσ.salient hτ'.salient).symm
            (ToricRay.prodSplit hσ.salient hτ'.salient G) :=
          ((ToricRay.prodSplit hσ.salient hτ'.salient).symm_apply_apply G).symm
        _ = (ToricRay.prodSplit hσ.salient hτ'.salient).symm (Sum.inl ρ) :=
          congrArg (ToricRay.prodSplit hσ.salient hτ'.salient).symm hG
        _ = ToricRay.prodInl hτ'.salient ρ :=
          ToricRay.prodSplit_symm_inl hσ.salient hτ'.salient ρ
    have hidx : ((ToricRay.prodSplit hσ.salient hτ'.salient).toEmbedding.trans
        ((r.sumMap r').trans finSumFinEquiv.toEmbedding)) G
        = finSumFinEquiv (Sum.inl (r ρ)) := by
      simp [hG]
    rw [hidx, hBinl, hGρ]
    exact (hb.isPrimitiveGenerator_apply ρ).prodInl hτ'.salient
  · have hGρ : G = ToricRay.prodInr hσ.salient ρ := by
      calc
        G = (ToricRay.prodSplit hσ.salient hτ'.salient).symm
            (ToricRay.prodSplit hσ.salient hτ'.salient G) :=
          ((ToricRay.prodSplit hσ.salient hτ'.salient).symm_apply_apply G).symm
        _ = (ToricRay.prodSplit hσ.salient hτ'.salient).symm (Sum.inr ρ) :=
          congrArg (ToricRay.prodSplit hσ.salient hτ'.salient).symm hG
        _ = ToricRay.prodInr hσ.salient ρ :=
          ToricRay.prodSplit_symm_inr hσ.salient hτ'.salient ρ
    have hidx : ((ToricRay.prodSplit hσ.salient hτ'.salient).toEmbedding.trans
        ((r.sumMap r').trans finSumFinEquiv.toEmbedding)) G
        = finSumFinEquiv (Sum.inr (r' ρ)) := by
      simp [hG]
    rw [hidx, hBinr, hGρ]
    exact (hb'.isPrimitiveGenerator_apply ρ).prodInr hσ.salient

/-! ### Two extending bases -/

/-- The complementary block of the transition matrix between two bases indexed by a splitting of
the index set into the rays of a cone and a common complement, both carrying the primitive
generator of a ray at the index of that ray, is unimodular: the matrix has the block form
`[[1, B], [0, D]]`, because a salient ray in an integral lattice has only one primitive generator.
This is the unimodularity hypothesis used by the analytic change of chart. -/
theorem isUnit_det_toMatrix_submatrix_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hi : IsIntegralLattice i) (hσ : (σ : ConvexCone ℝ V).Salient)
    {B B' : Module.Basis (ToricRay σ ⊕ ι) ℤ N}
    (hB : ∀ ρ, IsPrimitiveGenerator i ρ (B (Sum.inl ρ)))
    (hB' : ∀ ρ, IsPrimitiveGenerator i ρ (B' (Sum.inl ρ))) :
    IsUnit ((B'.toMatrix B).submatrix Sum.inr Sum.inr).det := by
  classical
  have := hi.finite
  have := Module.Finite.finite_basis B
  have : Finite (ToricRay σ) :=
    Finite.of_injective (Sum.inl : ToricRay σ → ToricRay σ ⊕ ι) Sum.inl_injective
  have _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  -- Every ray of a salient cone is salient, by `ConvexCone.Salient.anti` along the face inclusion.
  have hray : ∀ ρ : ToricRay σ, (ρ.toPointedCone : ConvexCone ℝ V).Salient :=
    fun ρ ↦ hσ.anti fun _ hx ↦ ρ.val.isFaceOf.le hx
  have hblocks : B'.toMatrix B = Matrix.fromBlocks 1
      ((B'.toMatrix B).submatrix Sum.inl Sum.inr) 0
      ((B'.toMatrix B).submatrix Sum.inr Sum.inr) := by
    ext x y
    rcases x with ρ' | j' <;> rcases y with ρ | k <;> simp only [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.submatrix_apply, Matrix.zero_apply]
    -- The ray block is the identity, since the two bases agree at the indices of a ray.
    · rw [Module.Basis.toMatrix_apply, (hB ρ).unique hi (hray ρ) (hB' ρ), Module.Basis.repr_self,
        Matrix.one_apply]
      simp [Finsupp.single_apply, eq_comm]
    -- The nonray-row, ray-column block vanishes, since a nonray index is not a ray index.
    · rw [Module.Basis.toMatrix_apply, (hB ρ).unique hi (hray ρ) (hB' ρ), Module.Basis.repr_self]
      simp
  let _ : Invertible (B'.toMatrix B) := B'.invertibleToMatrix B
  have h := Matrix.isUnit_det_of_invertible (B'.toMatrix B)
  rwa [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h

namespace IsExtendingBasis

variable {n n' : ℕ} {b : Module.Basis (Fin n) ℤ N} {b' : Module.Basis (Fin n') ℤ N}
  {r : ToricRay σ ↪ Fin n} {r' : ToricRay σ ↪ Fin n'}

/-- An extending basis, reindexed along a splitting of its index set into the rays of the cone and
a complement compatibly with the ray indexing, carries the primitive generator of a ray at the
index of that ray. This is the hypothesis shape consumed by
`TauCeti.Toric.regularDualSemigroupEquiv`. -/
theorem isPrimitiveGenerator_reindex {ι : Type*} (hb : IsExtendingBasis i b r)
    (e : ToricRay σ ⊕ ι ≃ Fin n) (he : ∀ ρ, e (Sum.inl ρ) = r ρ) (ρ : ToricRay σ) :
    IsPrimitiveGenerator i ρ (b.reindex e.symm (Sum.inl ρ)) := by
  simpa [he ρ] using hb.isPrimitiveGenerator_apply ρ

/-- Two integral bases extending the primitive ray generators of a cone carry the same vector at
the indices of a given salient ray: both are primitive generators of that ray, and a salient ray in
an integral lattice has only one. Only the ray itself has to be salient; for a ray of a salient
ambient cone this follows from `ConvexCone.Salient.anti` along the face inclusion. -/
theorem basis_apply_eq (hi : IsIntegralLattice i) (hb : IsExtendingBasis i b r)
    (hb' : IsExtendingBasis i b' r') (ρ : ToricRay σ)
    (hρ : (ρ.toPointedCone : ConvexCone ℝ V).Salient) :
    b (r ρ) = b' (r' ρ) :=
  (hb.isPrimitiveGenerator_apply ρ).unique hi hρ (hb'.isPrimitiveGenerator_apply ρ)

/-- The salient ray columns of the transition matrix between two extending bases are standard
columns. -/
theorem repr_basis_apply (hi : IsIntegralLattice i) (hb : IsExtendingBasis i b r)
    (hb' : IsExtendingBasis i b' r') (ρ : ToricRay σ)
    (hρ : (ρ.toPointedCone : ConvexCone ℝ V).Salient) :
    b'.repr (b (r ρ)) = Finsupp.single (r' ρ) 1 := by
  rw [hb.basis_apply_eq hi hb' ρ hρ, Module.Basis.repr_self]

/-- The entries of a ray column of the transition matrix between two extending bases: the column of
the index that `b` assigns to a ray carries a single `1`, in the row that `b'` assigns to that same
ray, and zeroes elsewhere. Splitting both index sets into ray and nonray indices, this is the
`[[P, B], [0, C]]` shape of the matrix, with `P` the comparison of the two ray indexings. When both
splittings are indexed by the rays themselves, `P` is the identity and `C` is unimodular, by
`TauCeti.Toric.IsExtendingBasis.isUnit_det_toMatrix_compl`. -/
theorem toMatrix_apply (hi : IsIntegralLattice i) (hb : IsExtendingBasis i b r)
    (hb' : IsExtendingBasis i b' r') (ρ : ToricRay σ)
    (hρ : (ρ.toPointedCone : ConvexCone ℝ V).Salient)
    (j : Fin n') : b'.toMatrix b j (r ρ) = if j = r' ρ then 1 else 0 := by
  rw [Module.Basis.toMatrix_apply, hb.repr_basis_apply hi hb' ρ hρ, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The nonray-row, ray-column block of the transition matrix between two extending bases
vanishes at a salient ray. -/
theorem toMatrix_apply_eq_zero (hi : IsIntegralLattice i) (hb : IsExtendingBasis i b r)
    (hb' : IsExtendingBasis i b' r') (ρ : ToricRay σ)
    (hρ : (ρ.toPointedCone : ConvexCone ℝ V).Salient)
    {j : Fin n'} (hj : j ≠ r' ρ) : b'.toMatrix b j (r ρ) = 0 := by
  simp [hb.toMatrix_apply hi hb' ρ hρ, hj]

/-- The complementary block of the transition matrix between two extending bases is unimodular.
For compatible splittings of both index sets into the rays of the cone and a common complement
`ι`, the transition matrix has the block form `[[1, B], [0, D]]`, with `D` unimodular. This is
the unimodularity hypothesis used by the analytic change of chart. -/
theorem isUnit_det_toMatrix_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hi : IsIntegralLattice i) (hσ : (σ : ConvexCone ℝ V).Salient)
    (hb : IsExtendingBasis i b r) (hb' : IsExtendingBasis i b' r')
    (e : ToricRay σ ⊕ ι ≃ Fin n) (e' : ToricRay σ ⊕ ι ≃ Fin n')
    (he : ∀ ρ, e (Sum.inl ρ) = r ρ) (he' : ∀ ρ, e' (Sum.inl ρ) = r' ρ) :
    IsUnit ((b'.toMatrix b).submatrix (fun j : ι ↦ e' (Sum.inr j))
      (fun k : ι ↦ e (Sum.inr k))).det := by
  have hmat : (((b'.reindex e'.symm).toMatrix (b.reindex e.symm)).submatrix Sum.inr Sum.inr) =
      (b'.toMatrix b).submatrix (fun j : ι ↦ e' (Sum.inr j)) (fun k : ι ↦ e (Sum.inr k)) := by
    ext j k
    simp [Module.Basis.toMatrix_apply]
  rw [← hmat]
  exact isUnit_det_toMatrix_submatrix_inr hi hσ (hb.isPrimitiveGenerator_reindex e he)
    (hb'.isPrimitiveGenerator_reindex e' he')

/-- Two extending bases of the same cone admit compatible splittings of their index sets into the
rays of the cone and a common complement `Fin l`, in which the transition matrix has the block form
`[[1, B], [0, D]]` with `D` unimodular. The two index sets have the same size, both being the rank
of the lattice, so the same `l` serves for both. -/
theorem exists_isUnit_det_toMatrix_compl (hi : IsIntegralLattice i)
    (hσ : (σ : ConvexCone ℝ V).Salient)
    (hb : IsExtendingBasis i b r) (hb' : IsExtendingBasis i b' r') :
    ∃ (l : ℕ) (e : ToricRay σ ⊕ Fin l ≃ Fin n) (e' : ToricRay σ ⊕ Fin l ≃ Fin n'),
      (∀ ρ, e (Sum.inl ρ) = r ρ) ∧ (∀ ρ, e' (Sum.inl ρ) = r' ρ) ∧
        IsUnit ((b'.toMatrix b).submatrix (fun j : Fin l ↦ e' (Sum.inr j))
          (fun k : Fin l ↦ e (Sum.inr k))).det := by
  classical
  have hcard : ∀ {m l : ℕ} (_ : ToricRay σ ⊕ Fin l ≃ Fin m), Nat.card (ToricRay σ) + l = m := by
    intro m l f
    have _ : Finite (ToricRay σ) := Finite.of_injective _ (f.injective.comp Sum.inl_injective)
    simpa [Nat.card_sum] using (Nat.card_congr f)
  obtain ⟨l, e, he⟩ := r.exists_equiv_sum_fin
  obtain ⟨l', e', he'⟩ := r'.exists_equiv_sum_fin
  have hn : Module.finrank ℤ N = n := by simpa using Module.finrank_eq_card_basis b
  have hn' : Module.finrank ℤ N = n' := by simpa using Module.finrank_eq_card_basis b'
  obtain rfl : l' = l := by
    have h₁ := hcard e
    have h₂ := hcard e'
    omega
  exact ⟨_, e, e', he, he', isUnit_det_toMatrix_compl hi hσ hb hb' e e' he he'⟩

end IsExtendingBasis

namespace IsRegularCone

/-- The primitive ray generators of a regular cone can be placed at the left summand of a basis
indexed by the rays and a finite complementary type.  This is the indexing shape used by the
regular affine-coordinate equivalence. -/
theorem exists_basis_sum (h : IsRegularCone i σ) :
    ∃ (l : ℕ) (b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N),
  ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ)) := by
  obtain ⟨n, b, r, hb⟩ := h.exists_basis
  obtain ⟨l, e, he⟩ := r.exists_equiv_sum_fin
  exact ⟨l, b.reindex e.symm, hb.isPrimitiveGenerator_reindex e he⟩

end IsRegularCone

/-! ### Regular fans -/

namespace Fan

/-- A fan is *regular*, or smooth, when every one of its cones is regular. This is the hypothesis
under which the analytic realization of the fan is a complex manifold. -/
def IsRegular (Φ : Fan i) : Prop := ∀ ⦃σ⦄, σ ∈ Φ.cones → IsRegularCone i σ

/-- The characteristic property of a regular fan. -/
@[simp]
theorem isRegular_iff {Φ : Fan i} :
    Φ.IsRegular ↔ ∀ σ ∈ Φ.cones, IsRegularCone i σ := Iff.rfl

/-- The fan of a regular cone is regular: its cones are the faces of that cone. -/
theorem isRegular_ofCone (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    (ofCone hi hσ.toIsToricCone).IsRegular :=
  fun _ hτ ↦ hσ.of_isFaceOf ((mem_ofCone_cones hi hσ.toIsToricCone).1 hτ)

/-- The fan generated by finitely many cones is regular exactly when the generating cones are. -/
theorem isRegular_ofCones_iff (hi : IsIntegralLattice i) (S : Set (PointedCone ℝ V))
    (hS : S.Finite) (hSt : ∀ ⦃σ⦄, σ ∈ S → IsToricCone i σ)
    (hSinf : ∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → (σ ⊓ τ).IsFaceOf σ) :
    (ofCones hi S hS hSt hSinf).IsRegular ↔ ∀ σ ∈ S, IsRegularCone i σ := by
  refine ⟨fun h σ hσ ↦ h (subset_ofCones_cones hi S hS hSt hSinf hσ), ?_⟩
  intro h τ hτ
  obtain ⟨σ, hσ, hτσ⟩ := (mem_ofCones_cones hi S hS hSt hSinf).1 hτ
  exact (h σ hσ).of_isFaceOf hτσ

/-- A subfan of a regular fan is regular. -/
theorem IsRegular.subfan {Φ : Fan i} (hΦ : Φ.IsRegular) (S : Set (PointedCone ℝ V))
    (hS : S ⊆ Φ.cones) (hface : ∀ ⦃σ τ⦄, σ ∈ S → τ.IsFaceOf σ → τ ∈ S) :
    (Φ.subfan S hS hface).IsRegular := fun _ hσ ↦ hΦ (hS (by rwa [Φ.subfan_cones] at hσ))

end Fan

end TauCeti.Toric
