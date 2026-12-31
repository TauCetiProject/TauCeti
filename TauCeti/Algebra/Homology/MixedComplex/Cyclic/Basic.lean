/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Algebra.Homology.MixedComplex.Basic

/-!
# The cyclic complex of a mixed complex

For a mixed complex `(M, b, B)` and a formal variable `u` of homological degree `-2`, the cyclic
complex is `CC(M) = (M ⊗ k[u⁻¹], b + u B)`: its term in degree `n` is the direct sum
`⊕_{i ≥ 0} M_{n - 2 i}`, the coefficient of `u ^ (-i)` lying in `M_{n - 2 i}`, and `u` kills the
`u ^ 0`-column. On the summand `x_i` of `u ^ (-i)` the differential is `b x_i` in the column of
`u ^ (-i)` plus, for `i ≥ 1`, `B x_i` in the column of `u ^ (-(i - 1))`. It squares to zero
because `b² = 0`, `b B + B b = 0` and `B² = 0`. Its homology is the cyclic homology `HC_n(M)`.

The totalisation is a direct sum, not a product: for the mixed complex with `M_n = k` in every
degree and `b = B = 0`, the degree-zero term is `⊕_{i ≥ 0} k`, whereas the negative cyclic
complex `TauCeti.MixedComplex.negativeCyclic` has the product `∏_{i ≥ 0} k`. A morphism of mixed
complexes acts columnwise, since it commutes with `b` and `B`; this makes `CC` a functor. The
`u ^ 0`-column is a subcomplex: the inclusion `(M, b) ⟶ CC(M)` is the map `I` of Connes' `SBI`
sequence.

As for `CC⁻`, the `(b, u B)` bicomplex is not a double complex in Mathlib's sense (its operators
anticommute, and the column of `u ^ (-i)` is `M` shifted by `-2 i`), so the direct-sum total
complex `HomologicalComplex₂.total` is not used; the coproduct is formed directly in each degree.

## Main definitions

* `TauCeti.MixedComplex.cyclic`: the cyclic complex `CC(M)`, a chain complex indexed by `ℤ`, in a
  preadditive category with coproducts indexed by `ℕ`.
* `TauCeti.MixedComplex.cyclicDesc`: the morphism out of `CC(M)_n` with given columns.
* `TauCeti.MixedComplex.isColimitCyclicCofan`: `CC(M)_n` is the coproduct of its columns.
* `TauCeti.MixedComplex.cyclicMap`: the chain map induced by a morphism of mixed complexes.
* `TauCeti.MixedComplex.cyclicFunctor`: `CC` as a functor to chain complexes.
* `TauCeti.MixedComplex.toCyclic`: the inclusion of the `u ^ 0`-column, `(M, b) ⟶ CC(M)`.
* `TauCeti.MixedComplex.cyclicπZero`: the projection `CC(M)_n ⟶ M_n` onto the `u ^ 0`-column, a
  retraction of `TauCeti.MixedComplex.toCyclic`.
* `TauCeti.MixedComplex.cyclicDescOfB`: the extension to `CC(M)`, by zero on the other columns, of a
  chain map out of `(M, b)` which vanishes on the image of `B`.
* `TauCeti.MixedComplex.toCyclicNatTrans`: the natural transformation `forget ⟶ CC` with
  components `TauCeti.MixedComplex.toCyclic`.

## Main results

* `TauCeti.MixedComplex.cyclicι_d_zero`, `TauCeti.MixedComplex.cyclicι_d_succ`: the components
  of the differential on the column inclusions `TauCeti.MixedComplex.cyclicι`.
* `TauCeti.MixedComplex.cyclicι_cyclicMap_f`: the components of an induced map.
* `TauCeti.MixedComplex.toCyclic_naturality`: the inclusion of the `u ^ 0`-column is natural.
* `TauCeti.MixedComplex.isZero_cyclic_X`, `TauCeti.MixedComplex.isZero_cyclic_X_of_neg`: `CC(M)_n`
  vanishes when its columns do, in particular in negative degrees if `M` does.
* `TauCeti.MixedComplex.preservesColimitsOfShape_comp_cyclicFunctor`: `CC` commutes with the
  colimits of mixed complexes which are computed on the underlying `b`-complexes.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable [HasCoproductsOfShape ℕ C] (M : MixedComplex C)

/-- The term `⊕_{i ≥ 0} M_{n - 2 i}` of the cyclic complex in degree `n`. -/
private noncomputable abbrev cyclicX (n : ℤ) : C :=
  ∐ fun i : ℕ ↦ M.complex.X (n - 2 * i)

/-- The component of the differential `b + u B` from the `u ^ (-i)`-column in degree `n` to degree
`m`: `b x_0` for `i = 0`, and `b x_i` in the column of `u ^ (-i)` plus `B x_i` in the column of
`u ^ (-(i - 1))` for `i ≥ 1`. -/
private noncomputable def cyclicDCoeff (n m : ℤ) :
    (i : ℕ) → (M.complex.X (n - 2 * i) ⟶ M.cyclicX m)
  | 0 => M.complex.d _ _ ≫ Sigma.ι (fun j : ℕ ↦ M.complex.X (m - 2 * j)) 0
  | i + 1 => M.complex.d _ _ ≫ Sigma.ι (fun j : ℕ ↦ M.complex.X (m - 2 * j)) (i + 1) +
      M.B _ (m - 2 * (i : ℕ)) ≫ Sigma.ι (fun j : ℕ ↦ M.complex.X (m - 2 * j)) i

/-- The **cyclic complex** `CC(M) = (M ⊗ k[u⁻¹], b + u B)` of a mixed complex, with `u` of degree
`-2` and `u · u ^ 0 = 0`: the direct-sum totalisation `⊕_{i ≥ 0} M_{n - 2 i}` in degree `n`
(Loday and Quillen, Definition, p. 568). -/
noncomputable def cyclic : ChainComplex C ℤ where
  X := M.cyclicX
  d n m := Sigma.desc (M.cyclicDCoeff n m)
  shape n m h := by
    simp only [ComplexShape.down_Rel] at h
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | i <;>
      simp (disch := (try simp only [ComplexShape.down_Rel]); omega)
        [cyclicDCoeff, M.shape_B]
  d_comp_d' n m l hnm hml := by
    simp only [ComplexShape.down_Rel] at hnm hml
    subst hnm hml
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | _ | i <;>
      simp only [cyclicDCoeff, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Preadditive.comp_add,
        Preadditive.add_comp, Category.assoc, HomologicalComplex.d_comp_d_assoc, B_B_assoc,
        comp_zero, zero_comp, zero_add, add_zero]
    all_goals
      simp only [← Category.assoc]
      rw [← Preadditive.add_comp, M.d_B_add_B_d_of_eq ?_ ?_ ?_, zero_comp] <;> omega

/-- The term of `CC(M)` in degree `n` is `⊕_{i ≥ 0} M_{n - 2 i}`. -/
lemma cyclic_X (n : ℤ) :
    M.cyclic.X n = ∐ fun i : ℕ ↦ M.complex.X (n - 2 * i) :=
  (rfl)

/-- The inclusion `M_{n - 2 i} ⟶ CC(M)_n` of the column of `u ^ (-i)`. -/
noncomputable def cyclicι (n : ℤ) (i : ℕ) : M.complex.X (n - 2 * i) ⟶ M.cyclic.X n :=
  Sigma.ι (fun i : ℕ ↦ M.complex.X (n - 2 * i)) i

/-- Two morphisms out of `CC(M)_n` agreeing on every column are equal. -/
@[ext]
lemma cyclic_hom_ext {n : ℤ} {Z : C} {f g : M.cyclic.X n ⟶ Z}
    (h : ∀ i, M.cyclicι n i ≫ f = M.cyclicι n i ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

/-- The morphism out of `CC(M)_n` given by `φ i` on the column of `u ^ (-i)`. -/
noncomputable def cyclicDesc (n : ℤ) {Z : C} (φ : ∀ i : ℕ, M.complex.X (n - 2 * i) ⟶ Z) :
    M.cyclic.X n ⟶ Z :=
  Sigma.desc φ

/-- On the column of `u ^ (-i)`, `cyclicDesc n φ` is `φ i`. -/
@[simp, reassoc]
lemma cyclicι_cyclicDesc (n : ℤ) {Z : C} (φ : ∀ i : ℕ, M.complex.X (n - 2 * i) ⟶ Z) (i : ℕ) :
    M.cyclicι n i ≫ M.cyclicDesc n φ = φ i :=
  Sigma.ι_comp_desc _ _

/-- The column inclusions exhibit `CC(M)_n` as the coproduct of the columns `M_{n - 2 i}`. -/
noncomputable def isColimitCyclicCofan (n : ℤ) :
    IsColimit (Cofan.mk (M.cyclic.X n) (M.cyclicι n)) :=
  coproductIsCoproduct fun i : ℕ ↦ M.complex.X (n - 2 * i)

/-- Transporting along an equality of degrees commutes with the inclusion of a column. -/
@[reassoc]
lemma cyclicι_XIsoOfEq_hom {n n' : ℤ} (h : n = n') (i : ℕ) :
    M.cyclicι n i ≫ (M.cyclic.XIsoOfEq h).hom =
      (M.complex.XIsoOfEq (by omega)).hom ≫ M.cyclicι n' i := by
  subst h
  simp

/-- On the `u ^ 0`-column the differential of `CC(M)` is `b`. -/
@[simp, reassoc]
lemma cyclicι_d_zero (n m : ℤ) :
    M.cyclicι n 0 ≫ M.cyclic.d n m = M.complex.d _ _ ≫ M.cyclicι m 0 :=
  Sigma.ι_comp_desc _ _

/-- On the `u ^ (-(i + 1))`-column the differential of `CC(M)` is `b` into the same column plus
`B` into the column of `u ^ (-i)`. -/
@[simp, reassoc]
lemma cyclicι_d_succ (n m : ℤ) (i : ℕ) :
    M.cyclicι n (i + 1) ≫ M.cyclic.d n m =
      M.complex.d _ _ ≫ M.cyclicι m (i + 1) + M.B _ _ ≫ M.cyclicι m i :=
  Sigma.ι_comp_desc _ _

/-- The inclusion of the `u ^ 0`-column `(M, b) ⟶ CC(M)`, the map `I` of Connes' `SBI`
sequence. -/
noncomputable def toCyclic : M.complex ⟶ M.cyclic where
  f n := (M.complex.XIsoOfEq (by simp)).hom ≫ M.cyclicι n 0
  comm' n m _ := by
    simp only [Category.assoc, cyclicι_d_zero, HomologicalComplex.XIsoOfEq_hom_comp_d_assoc,
      HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]

/-- The component of `toCyclic` in degree `n`. -/
@[simp, reassoc]
lemma toCyclic_f (n : ℤ) :
    M.toCyclic.f n = (M.complex.XIsoOfEq (by simp)).hom ≫ M.cyclicι n 0 :=
  (rfl)

/-- The projection `CC(M)_n ⟶ M_n` onto the `u ^ 0`-column: the identity on that column and zero
on the others. -/
noncomputable def cyclicπZero (n : ℤ) : M.cyclic.X n ⟶ M.complex.X n :=
  M.cyclicDesc n fun i ↦ if h : i = 0 then (M.complex.XIsoOfEq (by simp [h])).hom else 0

/-- On the `u ^ 0`-column the projection `cyclicπZero` is the identity. -/
@[reassoc (attr := simp)]
lemma cyclicι_cyclicπZero_zero (n : ℤ) :
    M.cyclicι n 0 ≫ M.cyclicπZero n = (M.complex.XIsoOfEq (by simp)).hom := by
  simp [cyclicπZero]

/-- On the column of `u ^ (-(i + 1))` the projection `cyclicπZero` vanishes. -/
@[reassoc (attr := simp)]
lemma cyclicι_cyclicπZero_succ (n : ℤ) (i : ℕ) :
    M.cyclicι n (i + 1) ≫ M.cyclicπZero n = 0 := by
  simp [cyclicπZero]

/-- The projection onto the `u ^ 0`-column is a retraction of its inclusion. -/
@[reassoc]
lemma toCyclic_f_cyclicπZero (n : ℤ) : M.toCyclic.f n ≫ M.cyclicπZero n = 𝟙 _ := by
  simp

/-- The inclusion of the `u ^ 0`-column is a split monomorphism. -/
instance (n : ℤ) : Mono (M.toCyclic.f n) :=
  mono_of_mono_fac (M.toCyclic_f_cyclicπZero n)

/-- `CC(M)_n = ⊕_{i ≥ 0} M_{n - 2 i}` vanishes when each of its columns does. -/
lemma isZero_cyclic_X {n : ℤ} (h : ∀ i : ℕ, IsZero (M.complex.X (n - 2 * i))) :
    IsZero (M.cyclic.X n) :=
  (IsZero.iff_id_eq_zero _).2 (M.cyclic_hom_ext fun i ↦ (h i).eq_of_src _ _)

/-- If `M` vanishes in negative degrees, so does `CC(M)`. -/
lemma isZero_cyclic_X_of_neg (hM : ∀ n < 0, IsZero (M.complex.X n)) {n : ℤ} (hn : n < 0) :
    IsZero (M.cyclic.X n) :=
  M.isZero_cyclic_X fun _ ↦ hM _ (by omega)

variable {M} {N P : MixedComplex C}

/-- The chain map `CC(M) ⟶ CC(N)` induced by a morphism of mixed complexes, acting on each
column. -/
noncomputable def cyclicMap (f : M ⟶ N) : M.cyclic ⟶ N.cyclic where
  f n := Limits.Sigma.map fun i : ℕ ↦ f.hom.f (n - 2 * i)
  comm' n m _ := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | i
    · simp [cyclic, cyclicDCoeff]
    · simp [cyclic, cyclicDCoeff, Preadditive.add_comp, Preadditive.comp_add]

/-- The components of the chain map induced by a morphism of mixed complexes. -/
@[simp, reassoc]
lemma cyclicι_cyclicMap_f (f : M ⟶ N) (n : ℤ) (i : ℕ) :
    M.cyclicι n i ≫ (cyclicMap f).f n = f.hom.f (n - 2 * i) ≫ N.cyclicι n i :=
  Limits.Sigma.ι_map (fun i : ℕ ↦ f.hom.f (n - 2 * i)) i

/-- The identity of a mixed complex induces the identity of `CC`. -/
@[simp]
lemma cyclicMap_id : cyclicMap (𝟙 M) = 𝟙 M.cyclic := by
  ext n : 1
  simp only [cyclicMap, id_hom, HomologicalComplex.id_f]
  exact Limits.Sigma.map_id

/-- `CC` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma cyclicMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    cyclicMap (f ≫ g) = cyclicMap f ≫ cyclicMap g := by
  ext n : 1
  simp only [cyclicMap, comp_hom, HomologicalComplex.comp_f]
  exact (Limits.Sigma.map_comp_map _ _).symm

@[simp]
lemma cyclicMap_zero : cyclicMap (0 : M ⟶ N) = 0 := by
  ext n : 1
  refine M.cyclic_hom_ext fun i ↦ ?_
  simp

/-- `CC` takes sums of morphisms of mixed complexes to sums. -/
@[simp]
lemma cyclicMap_add (f g : M ⟶ N) : cyclicMap (f + g) = cyclicMap f + cyclicMap g := by
  ext n : 1
  refine M.cyclic_hom_ext fun i ↦ ?_
  simp [Preadditive.add_comp, Preadditive.comp_add]

/-- The inclusion of the `u ^ 0`-column is natural: `f ≫ I_N = I_M ≫ CC(f)`. -/
@[reassoc]
lemma toCyclic_naturality (f : M ⟶ N) : f.hom ≫ N.toCyclic = M.toCyclic ≫ cyclicMap f := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, toCyclic_f, Category.assoc, cyclicι_cyclicMap_f,
    HomologicalComplex.XIsoOfEq_hom_naturality_assoc]

/-- The projection onto the `u ^ 0`-column is natural: `CC(f) ≫ π₀ = π₀ ≫ f`. -/
@[reassoc]
lemma cyclicπZero_naturality (f : M ⟶ N) (n : ℤ) :
    (cyclicMap f).f n ≫ N.cyclicπZero n = M.cyclicπZero n ≫ f.hom.f n := by
  refine M.cyclic_hom_ext fun i ↦ ?_
  rcases i with _ | i <;>
    simp [cyclicι_cyclicMap_f_assoc, HomologicalComplex.XIsoOfEq_hom_naturality]

/-! ### Morphisms out of the cyclic complex which vanish on `B` -/

section DescOfB

variable (M) {L : ChainComplex C ℤ} (q : M.complex ⟶ L) (hq : ∀ i j, M.B i j ≫ q.f j = 0)

/-- A chain map `q` out of `(M, b)` which vanishes on the image of `B` extends to `CC(M)`, by zero
on the columns of `u ^ (-i)` for `i ≥ 1`. -/
noncomputable def cyclicDescOfB : M.cyclic ⟶ L where
  f n := M.cyclicπZero n ≫ q.f n
  comm' n m _ := by
    refine M.cyclic_hom_ext fun i ↦ ?_
    rcases i with _ | _ | i
    · simp [cyclicι_d_zero_assoc]
    · simp [cyclicι_d_succ_assoc, hq]
    · simp [cyclicι_d_succ_assoc]

/-- In each degree, `cyclicDescOfB q` is the projection onto the `u ^ 0`-column followed by `q`. -/
@[simp]
lemma cyclicDescOfB_f (n : ℤ) : (M.cyclicDescOfB q hq).f n = M.cyclicπZero n ≫ q.f n := (rfl)

/-- The extension of `q` to `CC(M)` restricts to `q` on the `u ^ 0`-column. -/
@[reassoc (attr := simp)]
lemma toCyclic_cyclicDescOfB : M.toCyclic ≫ M.cyclicDescOfB q hq = q := by
  ext n
  simp

/-- The extension of `q` to `CC(M)`, followed by a chain map `g`, is the extension of `q ≫ g`. -/
@[reassoc]
lemma cyclicDescOfB_comp {L' : ChainComplex C ℤ} (g : L ⟶ L') :
    M.cyclicDescOfB q hq ≫ g =
      M.cyclicDescOfB (q ≫ g) (fun i j ↦ by simp [reassoc_of% hq i j]) := by
  ext n : 1
  simp

variable {M}

/-- The extension to the cyclic complex is natural in the mixed complex. -/
@[reassoc]
lemma cyclicMap_cyclicDescOfB (f : N ⟶ M) :
    cyclicMap f ≫ M.cyclicDescOfB q hq =
      N.cyclicDescOfB (f.hom ≫ q) (fun i j ↦ by
        rw [HomologicalComplex.comp_f, ← f.comm_B_assoc, hq, comp_zero]) := by
  ext n : 1
  simp [cyclicπZero_naturality_assoc]

end DescOfB

variable (C) in
/-- The cyclic complex as a functor from mixed complexes to chain complexes. -/
@[expose, simps]
noncomputable def cyclicFunctor : MixedComplex C ⥤ ChainComplex C ℤ where
  obj M := M.cyclic
  map f := cyclicMap f

/-- `CC` is an additive functor. -/
instance : (cyclicFunctor C).Additive where
  map_add := cyclicMap_add _ _

variable (C) in
/-- The inclusion of the `u ^ 0`-column as a natural transformation from the forgetful functor to
`CC`. -/
@[expose, simps]
noncomputable def toCyclicNatTrans : forget C ⟶ cyclicFunctor C where
  app M := M.toCyclic
  naturality _ _ f := toCyclic_naturality f

/-! ### Colimits -/

/-- The cyclic complex commutes with the colimits which are computed on underlying `b`-complexes. -/
lemma preservesColimitsOfShape_comp_cyclicFunctor {D J : Type*} [Category* D] [Category* J]
    [HasColimitsOfShape J C] (G : D ⥤ MixedComplex C) [PreservesColimitsOfShape J (G ⋙ forget C)] :
    PreservesColimitsOfShape J (G ⋙ cyclicFunctor C) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ by
    let hG (i : ℕ) : IsColimit
        (((G ⋙ forget C) ⋙ HomologicalComplex.eval C _ (n - 2 * i)).mapCocone c) :=
      isColimitOfPreserves _ hc
    -- The components of a cocone on `CC(G)_n` on the columns form cocones on the columns of `G`.
    let t (s : Cocone (K ⋙ (G ⋙ cyclicFunctor C) ⋙ HomologicalComplex.eval C _ n)) (i : ℕ) :
        Cocone (K ⋙ (G ⋙ forget C) ⋙ HomologicalComplex.eval C _ (n - 2 * i)) :=
      { pt := s.pt
        ι :=
          { app j := (G.obj (K.obj j)).cyclicι n i ≫ s.ι.app j
            naturality j j' φ :=
              (cyclicι_cyclicMap_f_assoc _ n i _).symm.trans <|
                ((G.obj (K.obj j)).cyclicι n i ≫= s.w φ).trans (Category.comp_id _).symm } }
    -- The maps of the functors composed here are the components of `cyclicMap` by definition, so
    -- the lemmas on `cyclicι` apply to them directly.
    exact ⟨
      { desc s := (G.obj c.pt).cyclicDesc n fun i ↦ (hG i).desc (t s i)
        fac s j := (G.obj (K.obj j)).cyclic_hom_ext fun i ↦
          (cyclicι_cyclicMap_f_assoc _ n i _).trans <|
            ((G.map (c.ι.app j)).hom.f _ ≫= (G.obj c.pt).cyclicι_cyclicDesc n _ i).trans
              ((hG i).fac (t s i) j)
        uniq s m hm := (G.obj c.pt).cyclic_hom_ext fun i ↦
          .trans ((hG i).uniq (t s i) _ fun j ↦ (cyclicι_cyclicMap_f_assoc _ n i _).symm.trans
            ((G.obj (K.obj j)).cyclicι n i ≫= hm j))
              ((G.obj c.pt).cyclicι_cyclicDesc n (fun i ↦ (hG i).desc (t s i)) i).symm }⟩⟩⟩

end MixedComplex

end TauCeti
