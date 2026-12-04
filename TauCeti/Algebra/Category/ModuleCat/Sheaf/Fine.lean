/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import TauCeti.Topology.Sheaves.Fine

/-!
# Partitions of unity on sheaves of modules

Let `R` be a sheaf of rings on a topological space `X` and `M` a sheaf of `R`-modules. A global
section `r` of `R` acts on the abelian sheaf underlying `M` by multiplication: over an open `W`
it sends `m` to `r|_W • m` (`SheafOfModules.smulEnd`). This file shows that a family of global
sections of `R` which is a partition of unity in the ring-theoretic sense — each member vanishes
on an open set which together with the corresponding member of a cover is everything, and near
every point only finitely many members are nonzero and they sum to `1` — acts on `M` as a sheaf
partition of unity (`SheafOfModules.isPartitionOfUnity_smulEnd`). Thus every module sheaf over a
sheaf of rings with such partitions of unity is fine (`TopCat.Sheaf.IsFine`) and hence has no
higher sheaf cohomology. This applies to the sheaf of smooth functions on a Hausdorff, `σ`-compact,
finite-dimensional smooth manifold (`SheafOfModules.isFine_toSheaf_obj_of_smoothSheafCommRing`).

## Main declarations

* `SheafOfModules.smulEnd`: multiplication by a global section of the ring sheaf, as an
  endomorphism of the underlying abelian sheaf.
* `SheafOfModules.isPartitionOfUnity_smulEnd`: ring-theoretic partitions of unity act as sheaf
  partitions of unity on every module sheaf.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, Paris, 1958, Chapitre II,
  §3.7 (fine sheaves and modules over them).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter IV, Lemma (4.18) and
  Corollary (4.19).
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe w v u

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{w}}
  (M : SheafOfModules.{v} R)

/-- Multiplication by a global section `r` of the sheaf of rings `R`, as an endomorphism of the
abelian sheaf underlying the `R`-module sheaf `M`: over an open `W` it sends `m` to `r|_W • m`. -/
def smulEnd (r : R.obj.obj (op ⊤)) : (toSheaf R).obj M ⟶ (toSheaf R).obj M where
  hom :=
    { app W := ((M.val.obj W).smul (R.obj.map (Opens.leTop W.unop).op r)).asHom
      naturality {W W'} f := by
        have h : R.obj.map f (R.obj.map (Opens.leTop W.unop).op r) =
            R.obj.map (Opens.leTop W'.unop).op r := by
          rw [← RingCat.comp_apply, ← R.obj.map_comp]
          rfl
        exact (h ▸ PresheafOfModules.smul_map M.val f _).symm }

variable {M}

/-- Over an open `W`, `SheafOfModules.smulEnd M r` multiplies by the restriction of `r` to `W`. -/
@[simp]
theorem smulEnd_hom_app_apply (r : R.obj.obj (op ⊤)) (W : Opens X) (m : M.val.obj (op W)) :
    (M.smulEnd r).hom.app (op W) m = R.obj.map (Opens.leTop W).op r • m :=
  (rfl)

/-- Over an open `W`, `SheafOfModules.smulEnd M r` is the action of the restriction of `r` to `W`
on the module of sections of `M` over `W`. -/
private theorem smulEnd_hom_app (r : R.obj.obj (op ⊤)) (W : Opens X) :
    (M.smulEnd r).hom.app (op W) =
      ((M.val.obj (op W)).smul (R.obj.map (Opens.leTop W).op r)).asHom :=
  rfl

variable (M) in
/-- Endomorphisms of the abelian sheaf underlying `M` are equal once they agree over every open. -/
private theorem toSheaf_hom_ext {f g : (toSheaf R).obj M ⟶ (toSheaf R).obj M}
    (h : ∀ W : Opens X, f.hom.app (op W) = g.hom.app (op W)) : f = g :=
  Sheaf.hom_ext (NatTrans.ext (funext fun ⟨W⟩ ↦ h W))

/-! In the proofs below, the closing `rfl` only identifies the sections of `(toSheaf R).obj M`
over `W` with the abelian group underlying `M.val.obj (op W)`, which holds by definition of
`SheafOfModules.toSheaf`. -/

variable (M) in
/-- Multiplication by `0` is the zero endomorphism. -/
@[simp]
theorem smulEnd_zero : M.smulEnd 0 = 0 := by
  refine toSheaf_hom_ext M fun W ↦ ?_
  rw [smulEnd_hom_app, map_zero, map_zero, End.zero_asHom, ← InducedCategory.homAddEquiv_apply,
    map_zero, NatTrans.app_zero]
  rfl

variable (M) in
/-- Multiplication by `1` is the identity. -/
@[simp]
theorem smulEnd_one : M.smulEnd 1 = 𝟙 _ := by
  refine toSheaf_hom_ext M fun W ↦ ?_
  rw [smulEnd_hom_app, map_one, map_one, End.one_asHom, TopCat.Sheaf.id_app]
  rfl

/-- Multiplication by a sum is the sum of the multiplications. -/
@[simp]
theorem smulEnd_add (r s : R.obj.obj (op ⊤)) :
    M.smulEnd (r + s) = M.smulEnd r + M.smulEnd s := by
  refine toSheaf_hom_ext M fun W ↦ ?_
  rw [Sheaf.Hom.add_app, smulEnd_hom_app, smulEnd_hom_app, smulEnd_hom_app, map_add, map_add,
    End.add_asHom]
  rfl

/-- Multiplication by a finite sum is the sum of the multiplications. -/
@[simp]
theorem smulEnd_sum {ι : Type*} (s : Finset ι) (ρ : ι → R.obj.obj (op ⊤)) :
    M.smulEnd (∑ i ∈ s, ρ i) = ∑ i ∈ s, M.smulEnd (ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, smulEnd_add, ih]

/-- Multiplication by a product is the composite of the multiplications, the right factor
acting first. -/
@[simp]
theorem smulEnd_mul (r s : R.obj.obj (op ⊤)) :
    M.smulEnd (r * s) = M.smulEnd s ≫ M.smulEnd r := by
  refine toSheaf_hom_ext M fun W ↦ ?_
  rw [TopCat.Sheaf.comp_app, smulEnd_hom_app, smulEnd_hom_app, smulEnd_hom_app, map_mul, map_mul,
    End.mul_asHom]
  rfl

/-- Multiplication by a global section over `W` only depends on the restriction of the section
to any open `V` containing `W`. -/
theorem smulEnd_hom_app_eq_of_map_eq {r s : R.obj.obj (op ⊤)} {V W : Opens X} (hWV : W ≤ V)
    (h : R.obj.map (Opens.leTop V).op r = R.obj.map (Opens.leTop V).op s) :
    (M.smulEnd r).hom.app (op W) = (M.smulEnd s).hom.app (op W) := by
  have hres (t : R.obj.obj (op ⊤)) : R.obj.map (Opens.leTop W).op t =
      R.obj.map (homOfLE hWV).op (R.obj.map (Opens.leTop V).op t) := by
    rw [← RingCat.comp_apply, ← R.obj.map_comp]
    rfl
  ext m
  refine (smulEnd_hom_app_apply r W m).trans (Eq.trans ?_ (smulEnd_hom_app_apply s W m).symm)
  rw [hres, hres, h]

/-- A family of global sections `ρ` of the sheaf of rings `R` which is a partition of unity
subordinate to `U`, in the sense that each `ρ i` vanishes on an open `V i` with
`U i ⊔ V i = ⊤`, and near each point all but finitely many `ρ i` vanish and the remaining ones
sum to `1`, acts by multiplication as a sheaf partition of unity on every `R`-module sheaf. -/
theorem isPartitionOfUnity_smulEnd {ι : Type*} {U V : ι → Opens X} (ρ : ι → R.obj.obj (op ⊤))
    (hUV : ∀ i, U i ⊔ V i = ⊤) (hV : ∀ i, R.obj.map (Opens.leTop (V i)).op (ρ i) = 0)
    (hloc : ∀ x : X, ∃ N : Opens X, x ∈ N ∧ ∃ s : Finset ι, (∀ i, i ∉ s → N ≤ V i) ∧
      ∑ i ∈ s, R.obj.map (Opens.leTop N).op (ρ i) = 1) :
    TopCat.Sheaf.IsPartitionOfUnity ((toSheaf R).obj M) U (fun i ↦ M.smulEnd (ρ i)) := by
  refine TopCat.Sheaf.isPartitionOfUnity_iff.2 ⟨V, hUV, fun i W hW ↦ ?_, fun x ↦ ?_⟩
  · rw [smulEnd_hom_app_eq_of_map_eq hW ((hV i).trans (map_zero _).symm), smulEnd_zero]
    simp
  · obtain ⟨N, hxN, s, hsV, hsum⟩ := hloc x
    refine ⟨N, hxN, s, hsV, fun W hW ↦ ?_⟩
    have hN : R.obj.map (Opens.leTop N).op (∑ i ∈ s, ρ i) = R.obj.map (Opens.leTop N).op 1 := by
      rw [map_sum, hsum, map_one]
    have happ : ∑ i ∈ s, (M.smulEnd (ρ i)).hom.app (op W) =
        (M.smulEnd (∑ i ∈ s, ρ i)).hom.app (op W) := by
      rw [smulEnd_sum, ← InducedCategory.homAddEquiv_apply, map_sum]
      simp
    rw [happ, smulEnd_hom_app_eq_of_map_eq hW hN, smulEnd_one, TopCat.Sheaf.id_app]

end SheafOfModules
