/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.SchubertBound
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Minuscule
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.LocallyCorepresentable
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Grassmannian
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.RingTheory.Grassmannian.WittVector

/-!
# Minuscule Schubert cells in the Witt vector affine Grassmannian

Let `p` be a prime and let `μ : Fin n → ℕ` have all entries equal to `0` or `1`. The points over a
perfect ring `S` with `p = 0` of the Schubert cell of type `μ` in the Witt vector affine
Grassmannian of `GLₙ` are the lattices `p W(S)ⁿ ⊆ Λ ⊆ W(S)ⁿ` for which `W(S)ⁿ ⧸ Λ` is finite
projective over `S = W(S) ⧸ (p)`, of rank the number `d` of entries of `μ` equal to `1`
(`TauCeti.AffineGrassmannian.mem_schubertCellWittLatticeSubfunctor_iff_isMinusculeModification`).
The type `μ` is minimal, so the cell is the whole bounded piece `Gr_{≤μ}`.

Over the perfect algebras over a commutative ring `k`, sending `Λ` to its reduction
`Λ ⧸ p W(S)ⁿ ⊆ Sⁿ` is an isomorphism from the cell to the restriction to perfect algebras of the
Grassmannian of quotients of rank `d` of `kⁿ`
(`TauCeti.AffineGrassmannian.schubertCellIsoGrassmannian`). So the minuscule cell is a perfect
scheme, the perfection of a Grassmannian. Neither perfectness of `k` nor `p = 0` in `k` is assumed;
the test algebras are perfect of characteristic `p`.

## Main definitions

* `TauCeti.AffineGrassmannian.perfectAlgebraSchubertCellWittLattice p n μ k`: the functor of
  points of the Schubert cell of type `μ` on perfect `k`-algebras.
* `TauCeti.AffineGrassmannian.schubertCellIsoGrassmannian`: the isomorphism from the cell to a
  Grassmannian, for `μ` with entries `0` and `1`.

## Main results

* `TauCeti.AffineGrassmannian.schubertCellWittLatticeSubfunctor_eq_of_forall_le_one`: a minuscule
  cell is equal to the bounded piece `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.mem_schubertCellIsoGrassmannian_hom_app_iff`: the isomorphism sends a
  lattice to its reduction modulo `p`.
* `TauCeti.AffineGrassmannian.isLocallyCorepresentable_perfectAlgebraSchubertCellWittLattice`:
  a minuscule cell is a perfect scheme.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
-/

public section

open CategoryTheory Finset Module TensorProduct
open scoped Module.Grassmannian

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ}

local notation "𝕎" => WittVector p

/-- **Minuscule types are minimal.** If all entries of `μ` are at most one, the Schubert cell of
type `μ` is the whole bounded piece `Gr_{≤μ}` of the Witt vector affine Grassmannian. -/
theorem schubertCellWittLatticeSubfunctor_eq_of_forall_le_one (hμ : ∀ i, μ i ≤ 1) :
    schubertCellWittLatticeSubfunctor.{u} p n μ = schubertWittLatticeSubfunctor p n μ :=
  le_antisymm (schubertCellWittLatticeSubfunctor_le μ) fun _ _ h ↦
    have h := mem_schubertWittLatticeSubfunctor.1 h
    mem_schubertCellWittLatticeSubfunctor.2 ⟨h.1, fun _ _ _ _ φ ↦
      (hasQuotientTypeLE_iff_hasQuotientType_of_forall_le_one hμ).1 (h.2 φ)⟩

/-- **Points of a minuscule cell.** If all entries of `μ` are at most one, the points of the
Schubert cell of type `μ` over a perfect ring `A` with `p = 0` are the lattices
`p W(A)ⁿ ⊆ Λ ⊆ W(A)ⁿ` for which `W(A)ⁿ ⧸ Λ` is finite projective over `W(A) ⧸ (p)` of rank the
number of entries of `μ` equal to one. -/
theorem mem_schubertCellWittLatticeSubfunctor_iff_isMinusculeModification
    {A : (isReducedFpAlgebra.{u} p).FullSubcategory} [PerfectRing A.obj p] (hμ : ∀ i, μ i ≤ 1)
    {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A ↔
      IsMinusculeModification (p : 𝕎 A.obj) #{i | 0 < μ i}
        (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ := by
  rw [mem_schubertCellWittLatticeSubfunctor_iff_exists_demazureFiltration,
    isMinusculeModification_iff_nonempty_demazureFiltration hμ]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨F, _⟩ ↦ ⟨F⟩, fun ⟨F⟩ ↦ ⟨F, F.N_eq_pow_smul_top_of_forall_le_one hμ⟩⟩

section Grassmannian

open _root_.CommAlgCat _root_.TauCeti.CommAlgCat FunctorOfPoints.Perfect

variable (k : Type u) [CommRing k]

variable (p n μ) in
/-- **The Schubert cell on perfect `k`-algebras.** A perfect `k`-algebra `S` in which `p = 0` goes
to the points over `S` of the Schubert cell of type `μ` in the Witt vector affine Grassmannian, and
a map of `k`-algebras to base change of lattices. -/
noncomputable abbrev perfectAlgebraSchubertCellWittLattice :
    PerfectFpAlgCat.{u} p k ⥤ Type u :=
  ObjectProperty.lift (isPerfectFpAlgebra.{u} p)
    (ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
    (fun S ↦ isPerfectFpAlgebra_iff.mpr (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property)) ⋙
      ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
        (schubertCellWittLatticeSubfunctor p n μ).toFunctor

variable {k} (S : PerfectFpAlgCat.{u} p k)

variable (hμ : ∀ i, μ i ≤ 1)

/-- The value at `S` of `schubertCellIsoGrassmannian`. -/
private noncomputable def cellEquiv :
    (perfectAlgebraSchubertCellWittLattice p n μ k).obj S ≃
      G(#{i | 0 < μ i}, S.obj ⊗[k] (Fin n → k); S.obj) :=
  have hS := CommAlgCat.isPerfectFpAlgebra_iff.mp S.property
  let A : (isReducedFpAlgebra.{u} p).FullSubcategory :=
    ⟨.of S.obj, isPerfectFpAlgebra_le_isReducedFpAlgebra _ (isPerfectFpAlgebra_iff.mpr hS)⟩
  have : PerfectRing A.obj p := hS.1
  ((Equiv.subtypeEquivRight fun _ ↦
    mem_schubertCellWittLatticeSubfunctor_iff_isMinusculeModification (A := A) hμ).trans
      (bialynickiBirulaEquiv (K := Localization.Away (p : 𝕎 S.obj)) _
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)))).trans
        (Grassmannian.wittReductionPiEquiv S.property.natCast_eq_zero)

/-- `cellEquiv` sends a lattice to its reduction modulo `p`. -/
private theorem mem_cellEquiv_iff
    {Λ : (perfectAlgebraSchubertCellWittLattice p n μ k).obj S}
    {z : S.obj ⊗[k] (Fin n → k)} {x : Fin n → 𝕎 S.obj}
    (hz : TensorProduct.piScalarRight k S.obj S.obj (Fin n) z = fun i ↦ (x i).coeff 0) :
    z ∈ (cellEquiv S hμ Λ).toSubmodule ↔
      (fun i ↦ algebraMap (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (x i)) ∈
        (Λ.val : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
          (Fin n → Localization.Away (p : 𝕎 S.obj))) := by
  rw [cellEquiv, Equiv.trans_apply, Grassmannian.mem_wittReductionPiEquiv_iff _ hz,
    Equiv.trans_apply, mk_mem_bialynickiBirulaEquiv_iff]
  -- Both sides are membership in the lattice underlying `Λ`: `Equiv.subtypeEquivRight` keeps it.
  exact Iff.rfl

/-- The functor of points of the cell sends a morphism to base change of lattices along the induced
map of Witt vectors. -/
theorem coe_perfectAlgebraSchubertCellWittLattice_map {S T : PerfectFpAlgCat.{u} p k}
    (f : S ⟶ T) (Λ : (perfectAlgebraSchubertCellWittLattice p n μ k).obj S) :
    ((perfectAlgebraSchubertCellWittLattice p n μ k).map f Λ).val =
      awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj)) Λ.val :=
  (rfl)

/-- `cellEquiv` commutes with base change along a map of perfect `k`-algebras. -/
private theorem map_cellEquiv {S T : PerfectFpAlgCat.{u} p k} (f : S ⟶ T)
    (Λ : (perfectAlgebraSchubertCellWittLattice p n μ k).obj S) :
    Grassmannian.map f.hom.hom (cellEquiv S hμ Λ) =
      cellEquiv T hμ ((perfectAlgebraSchubertCellWittLattice p n μ k).map f Λ) := by
  -- Both sides are points of the same rank, so one containment suffices. It is checked on the
  -- generators of the base change, which are the images of vectors with Witt vector lifts.
  refine Grassmannian.eq_of_le ?_
  rw [Grassmannian.map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  choose x hx using fun i ↦ WittVector.constantCoeff_surjective p
    (TensorProduct.piScalarRight k S.obj S.obj (Fin n) z i)
  have hx' : TensorProduct.piScalarRight k S.obj S.obj (Fin n) z = fun i ↦ (x i).coeff 0 :=
    funext fun i ↦ (hx i).symm
  refine (mem_cellEquiv_iff T hμ (x := fun i ↦ WittVector.map f.hom.hom (x i)) ?_).2 ?_
  · refine (TensorProduct.piScalarRight_rTensor S.obj f.hom.hom.toLinearMap z).trans ?_
    rw [hx']
    exact funext fun i ↦ (WittVector.map_coeff _ _ 0).symm
  · -- The image of the vector `x` of `Λ` is its coordinatewise image.
    rw [coe_perfectAlgebraSchubertCellWittLattice_map,
      show (fun i ↦ algebraMap (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj))
          (WittVector.map f.hom.hom (x i))) =
        (Localization.awayNatCastMap p (WittVector.map (f.hom.hom : S.obj →+* T.obj))).compLeft _
          fun i ↦ algebraMap _ _ (x i) by ext; simp]
    exact compLeft_mem_awayNatCastBaseChange _ ((mem_cellEquiv_iff S hμ hx').1 hz)

variable (p n μ k) in
/-- **Minuscule Schubert cells are perfected Grassmannians.** If all entries of `μ` are at most one,
the Schubert cell of type `μ` in the Witt vector affine Grassmannian, on perfect `k`-algebras, is
isomorphic to the Grassmannian of quotients of `kⁿ` of rank the number of entries of `μ` equal to
one. A lattice `Λ` over `S` goes to its reduction `Λ ⧸ p W(S)ⁿ ⊆ Sⁿ`
(`mem_schubertCellIsoGrassmannian_hom_app_iff`). -/
noncomputable def schubertCellIsoGrassmannian :
    perfectAlgebraSchubertCellWittLattice p n μ k ≅
      (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).ι ⋙
        Grassmannian.functor (R := k) (M := Fin n → k) #{i | 0 < μ i} :=
  -- The Grassmannian functor acts on morphisms by `Grassmannian.map`, by definition.
  NatIso.ofComponents (fun S ↦ (cellEquiv S hμ).toIso) fun f ↦
    ConcreteCategory.hom_ext _ _ fun Λ ↦ (map_cellEquiv hμ f Λ).symm

variable (k) in
/-- The point of the Grassmannian attached to a lattice `Λ` over `S` is the reduction of `Λ` modulo
`p`: a vector of `S ⊗ kⁿ` lies in it exactly when any lift of its coordinates to `W(S)` lies in
`Λ`. -/
theorem mem_schubertCellIsoGrassmannian_hom_app_iff
    {Λ : (perfectAlgebraSchubertCellWittLattice p n μ k).obj S}
    {z : S.obj ⊗[k] (Fin n → k)} {x : Fin n → 𝕎 S.obj}
    (hz : TensorProduct.piScalarRight k S.obj S.obj (Fin n) z = fun i ↦ (x i).coeff 0) :
    z ∈ ((schubertCellIsoGrassmannian p n μ k hμ).hom.app S Λ).toSubmodule ↔
      (fun i ↦ algebraMap (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (x i)) ∈
        (Λ.val : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
          (Fin n → Localization.Away (p : 𝕎 S.obj))) :=
  -- The component at `S` of `NatIso.ofComponents` is `cellEquiv S hμ`, and the value at `S` of the
  -- Grassmannian functor is the set of points over `S`, both by definition.
  mem_cellEquiv_iff S hμ hz

variable (k) in
include hμ in
/-- **Minuscule Schubert cells are perfect schemes.** If all entries of `μ` are at most one, the
Schubert cell of type `μ` on perfect `k`-algebras is a Zariski sheaf covered by open subfunctors
corepresented by perfect `k`-algebras. -/
theorem isLocallyCorepresentable_perfectAlgebraSchubertCellWittLattice :
    IsLocallyCorepresentable (perfectAlgebraSchubertCellWittLattice p n μ k) :=
  ((Grassmannian.isLocallyRepresentable k #{i | 0 < μ i} (Fin n → k)
    |>.isLocallyCorepresentable_perfect p (RingHom.id k)).of_iso
      (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
        (RingHom.commAlgCatRestrictScalarsId _ rfl) _ ≪≫ Functor.leftUnitor _))).of_iso
          (schubertCellIsoGrassmannian p n μ k hμ).symm

end Grassmannian

end TauCeti.AffineGrassmannian
