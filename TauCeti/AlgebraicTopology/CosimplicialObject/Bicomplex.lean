/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.Pairing
public import TauCeti.AlgebraicTopology.CosimplicialObject.Cup

/-!
# Products on the bicomplex of a cosimplicial cochain complex

A cosimplicial cochain complex `A` gives a bicomplex, its alternating coface map complex, with terms
`A^{s,t} = (A ⦋s⦌)ᵗ`. The horizontal differential is the alternating sum of the cofaces, and the
vertical one is the differential of the complexes `A ⦋s⦌`.

Let `A`, `B` and `D` be cosimplicial cochain complexes of modules with a product
(`CategoryTheory.CosimplicialObject.CochainPairing`): products `Aᵗ × B^{t'} → D^{t+t'}` in every
cosimplicial degree which obey the Leibniz rule for the differentials of the complexes and are
natural for the cosimplicial structure maps. Extending `a ∈ A^{s,t}` along the front `s`-face
`0, …, s` of `⦋s + s'⦌` and `b ∈ B^{s',t'}` along the back `s'`-face `s, …, s + s'`, and multiplying
the results in cosimplicial degree `s + s'`, gives a pairing of bicomplexes
(`CategoryTheory.CosimplicialObject.CochainPairing.pairing`). In the cosimplicial direction it is
the cup product `CategoryTheory.CosimplicialObject.CupPairing.cupBilin`, whose Leibniz rule is that
of the horizontal differential. The one of the vertical differential is that of the given products,
because the structure maps are cochain maps.

The cochains `C^•(X_s)` of a simplicial space, with their cup products, are the motivating example.

As for `CategoryTheory.CosimplicialObject.CupPairing.cupBilin`, the modules lie in the universe of
the ring, where the category of modules is monoidal.

## Main definitions and results

* `CategoryTheory.CosimplicialObject.alternatingCofaceMapComplex_obj_d_f`: the rows of the
  bicomplex.
* `CategoryTheory.CosimplicialObject.CochainPairing`: products of cosimplicial cochain complexes.
* `CategoryTheory.CosimplicialObject.CochainPairing.pairing`: the pairing of bicomplexes, with the
  formula `CategoryTheory.CosimplicialObject.CochainPairing.pairing_μ_apply`.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.2,
  for the front-face/back-face formula.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex₂ ComplexShape

open scoped Simplicial

universe u

namespace CategoryTheory.CosimplicialObject

/-- The row `t` of the bicomplex of a cosimplicial cochain complex `A` is the alternating coface map
complex of the cosimplicial object of the terms of degree `t`. -/
theorem alternatingCofaceMapComplex_obj_d_f {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} (A : CosimplicialObject (HomologicalComplex C c)) (s : ℕ)
    (t : ι) :
    (((alternatingCofaceMapComplex _).obj A).d s (s + 1)).f t =
      ((alternatingCofaceMapComplex _).obj (A ⋙ HomologicalComplex.eval C c t)).d s (s + 1) := by
  rw [AlternatingCofaceMapComplex.obj_d_eq, AlternatingCofaceMapComplex.obj_d_eq]
  simp only [HomologicalComplex.sum_f, HomologicalComplex.zsmul_f_apply, CosimplicialObject.δ]
  -- the cofaces of `A ⋙ eval C c t` are the components of those of `A` by definition of `⋙`
  rfl

variable {R : Type u} [CommRing R]

/-- **A product of cosimplicial cochain complexes** `A × B → D` of modules: products
`Aᵗ × B^{t'} → D^{t+t'}` in every cosimplicial degree which are natural for the structure maps and
for which the differentials of the complexes are derivations. -/
@[ext]
structure CochainPairing (A B D : CosimplicialObject (CochainComplex (ModuleCat.{u} R) ℕ)) where
  /-- The product of cochains of degrees `t` and `t'` in the cosimplicial degree `n`. -/
  μ (n : SimplexCategory) (t t' t'' : ℕ) (h : t + t' = t'') :
    (A.obj n).X t →ₗ[R] (B.obj n).X t' →ₗ[R] (D.obj n).X t''
  /-- The products are natural in the cosimplicial degree. -/
  naturality ⦃m n : SimplexCategory⦄ (α : m ⟶ n) (t t' t'' : ℕ) (h : t + t' = t'')
    (a : (A.obj m).X t) (b : (B.obj m).X t') :
    ((D.map α).f t'').hom (μ m t t' t'' h a b) =
      μ n t t' t'' h (((A.map α).f t).hom a) (((B.map α).f t').hom b)
  /-- The Leibniz rule for the differentials of the complexes. -/
  d_μ (n : SimplexCategory) (t t' t'' : ℕ) (h : t + t' = t'') (a : (A.obj n).X t)
    (b : (B.obj n).X t') :
    ((D.obj n).d t'' (t'' + 1)).hom (μ n t t' t'' h a b) =
      μ n (t + 1) t' (t'' + 1) (by omega) (((A.obj n).d t (t + 1)).hom a) b +
        (-1 : ℤ) ^ t • μ n t (t' + 1) (t'' + 1) (by omega) a
          (((B.obj n).d t' (t' + 1)).hom b)

namespace CochainPairing

variable {A B D : CosimplicialObject (CochainComplex (ModuleCat.{u} R) ℕ)}
  (P : CochainPairing A B D)

/-- The products of cochains of degrees `t` and `t'`, as a cup pairing of the cosimplicial modules
of terms of these degrees. -/
private def cupPairing (t t' t'' : ℕ) (h : t + t' = t'') :
    CupPairing (A ⋙ HomologicalComplex.eval _ (up ℕ) t) (B ⋙ HomologicalComplex.eval _ (up ℕ) t')
      (D ⋙ HomologicalComplex.eval _ (up ℕ) t'') :=
  CupPairing.mk' (fun n ↦ ModuleCat.ofHom (TensorProduct.lift (P.μ n t t' t'' h)))
    fun _ _ α ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun a b ↦
      (P.naturality α t t' t'' h a b).symm

/-- The cup product of `P.cupPairing` on elements of the bicomplexes. -/
private theorem cupPairing_cupBilin_apply (s t s' t' s'' t'' : ℕ) (hs : s + s' = s'')
    (ht : t + t' = t'') (a : (A.obj ⦋s⦌).X t) (b : (B.obj ⦋s'⦌).X t') :
    (P.cupPairing t t' t'' ht).cupBilin s s' s'' hs a b =
      P.μ ⦋s''⦌ t t' t'' ht
        (((A.map (SimplexCategory.subinterval 0 s (by omega))).f t).hom a)
        (((B.map (SimplexCategory.subinterval s s' (by omega))).f t').hom b) := by
  refine (CupPairing.cupBilin_apply (A := A ⋙ HomologicalComplex.eval _ (up ℕ) t)
    (B := B ⋙ HomologicalComplex.eval _ (up ℕ) t') _ s s' s'' hs a b).trans ?_
  rw [cupPairing, CupPairing.mk'_μ]
  -- `TensorProduct.lift` on a pure tensor, and the structure maps of `A ⋙ eval` again by definition
  rfl

/-- **The pairing of bicomplexes** given by a product of cosimplicial cochain complexes: the
front-face/back-face product in the cosimplicial direction
(`CategoryTheory.CosimplicialObject.CochainPairing.pairing_μ_apply`). -/
def pairing : Pairing ((alternatingCofaceMapComplex _).obj A)
    ((alternatingCofaceMapComplex _).obj B) ((alternatingCofaceMapComplex _).obj D) where
  μ s t s' t' s'' t'' hs ht := (P.cupPairing t t' t'' ht).cupBilin s s' s'' hs
  d_μ s t s' t' s'' t'' hs ht a b := by
    rw [alternatingCofaceMapComplex_obj_d_f, alternatingCofaceMapComplex_obj_d_f,
      alternatingCofaceMapComplex_obj_d_f]
    exact (P.cupPairing t t' t'' ht).d_cupBilin s s' s'' hs a b
  X_d_μ s t s' t' s'' t'' hs ht a b := by
    -- The vertical differential commutes with the structure maps of `A` and `B`. The terms of the
    -- bicomplex are those of `A ⦋s⦌` by definition, so the equations are composed as terms.
    have hA := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((A.map (SimplexCategory.subinterval (n := s'') 0 s (by omega))).comm t (t + 1))) a
    have hB := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((B.map (SimplexCategory.subinterval (n := s'') s s' (by omega))).comm t' (t' + 1))) b
    refine ((congrArg ((D.obj ⦋s''⦌).d t'' (t'' + 1)).hom
      (P.cupPairing_cupBilin_apply s t s' t' s'' t'' hs ht a b)).trans
        (P.d_μ ⦋s''⦌ t t' t'' ht _ _)).trans (congrArg₂ (· + (-1 : ℤ) ^ t • ·) ?_ ?_)
    · exact (congrArg (P.μ ⦋s''⦌ (t + 1) t' (t'' + 1) (by omega) · _) hA).trans
        (P.cupPairing_cupBilin_apply s (t + 1) s' t' s'' (t'' + 1) hs (by omega) _ b).symm
    · exact (congrArg (P.μ ⦋s''⦌ t (t' + 1) (t'' + 1) (by omega) _) hB).trans
        (P.cupPairing_cupBilin_apply s t s' (t' + 1) s'' (t'' + 1) hs (by omega) a _).symm

/-- The pairing of `a` of bidegree `(s, t)` and `b` of bidegree `(s', t')` is the product, in the
cosimplicial degree `s + s'`, of the extensions of `a` along the front `s`-face and of `b` along the
back `s'`-face. -/
theorem pairing_μ_apply (s t s' t' s'' t'' : ℕ) (hs : s + s' = s'') (ht : t + t' = t'')
    (a : (A.obj ⦋s⦌).X t) (b : (B.obj ⦋s'⦌).X t') :
    P.pairing.μ s t s' t' s'' t'' hs ht a b =
      P.μ ⦋s''⦌ t t' t'' ht
        (((A.map (SimplexCategory.subinterval 0 s (by omega))).f t).hom a)
        (((B.map (SimplexCategory.subinterval s s' (by omega))).f t').hom b) :=
  P.cupPairing_cupBilin_apply s t s' t' s'' t'' hs ht a b

end CochainPairing

end CategoryTheory.CosimplicialObject
