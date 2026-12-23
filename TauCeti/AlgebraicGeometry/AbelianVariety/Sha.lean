/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TateShafarevich
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# The Tate–Shafarevich group of an abelian variety

Let `A` be an abelian variety over a number field `K`. The **Tate–Shafarevich group** `Sha(A/K)` is
the group of classes in `H¹(K, A(Kˢ))` which restrict to zero in `H¹(K_v, A(Kˢ))` for every place
`v` of `K`, finite or infinite. It is Mathlib's `ContinuousCohomology.tateShafarevich` for the
discrete Galois module `A(Kˢ)`, in degree one, over the completions of `K` at all of its places.

The local cohomology here has coefficients in the fixed module `A(Kˢ)`, on which the Galois group
of `K_v` acts through that of `K`. The classical definition uses the module `A(K_vˢ)` instead. The
two agree because `H¹(K_v, A(Kˢ)) → H¹(K_v, A(K_vˢ))` is an isomorphism, which is not proved here;
see Milne, *Arithmetic Duality Theorems*, I, Remark 3.10.

A homomorphism `A ⟶ B` induces `Sha(A/K) → Sha(B/K)`, functorially and additively in the
homomorphism, and `[n]` induces multiplication by `n`.

## Main definitions

* `AbelianVariety.sha`: the Tate–Shafarevich group `Sha(A/K)`.
* `AbelianVariety.shaMap`: the map `Sha(A/K) → Sha(B/K)` of a homomorphism `A ⟶ B`.

## Main results

* `AbelianVariety.mem_sha_iff`: membership is triviality at every place.
* `AbelianVariety.sha_eq_ker_pi`: `Sha(A/K)` is the kernel of the map to the product of the local
  cohomology groups.
* `AbelianVariety.uniqueShaTrivial`: the trivial abelian variety has `Sha = 0`.
* `AbelianVariety.shaMap_mulBy`: `[n]` acts on `Sha(A/K)` as multiplication by `n`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3, Remark 3.10, and §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology TauCeti.GlobalNumberFields
open scoped Hom

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

variable [NumberField K]

variable (A) in
/-- **The Tate–Shafarevich group `Sha(A/K)`** of an abelian variety over a number field: the classes
in `H¹(K, A(Kˢ))` which vanish in `H¹(K_v, A(Kˢ))` for all places `v` of `K`, finite and
infinite. -/
def sha : AddSubgroup (continuousCohomology 1 A.pointRep) :=
  ContinuousCohomology.tateShafarevich (fun v : Place K ↦ v.Completion) A.pointRep 1

variable (A) in
/-- `Sha(A/K)` is Mathlib's Tate–Shafarevich group of the Galois module `A(Kˢ)`. -/
theorem sha_eq_tateShafarevich :
    A.sha = ContinuousCohomology.tateShafarevich (fun v : Place K ↦ v.Completion) A.pointRep 1 :=
  (rfl)

/-- **A class lies in `Sha(A/K)` exactly when it is trivial at every place of `K`.** -/
@[simp]
theorem mem_sha_iff {x : continuousCohomology 1 A.pointRep} :
    x ∈ A.sha ↔ ∀ v : Place K, (ContinuousCohomology.resMap
      (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 1).hom x = 0 :=
  ContinuousCohomology.mem_tateShafarevich _ _ _ _

variable (A) in
/-- **`Sha(A/K)` is the kernel of the localization map**
`H¹(K, A(Kˢ)) → ∏ᵥ H¹(K_v, A(Kˢ))`. -/
theorem sha_eq_ker_pi :
    A.sha = (AddMonoidHom.pi fun v : Place K ↦ (ContinuousCohomology.resMap
      (Field.absoluteGaloisGroup.map (algebraMap K v.Completion))
        (𝟙 (A.pointRep.res _)) 1).hom.toAddMonoidHom).ker :=
  ContinuousCohomology.tateShafarevich_eq_ker_pi _ _ _

/-- **The map `Sha(A/K) → Sha(B/K)`** of a homomorphism `φ : A ⟶ B`. -/
def shaMap (φ : A ⟶ B) : A.sha →+ B.sha :=
  ContinuousCohomology.tateShafarevichMap (fun v : Place K ↦ v.Completion) 1 (pointRepMap φ)

/-- `shaMap φ` is the restriction of the map induced by `φ` on `H¹(K, -)`. -/
@[simp]
theorem coe_shaMap (φ : A ⟶ B) (x : A.sha) :
    (shaMap φ x : continuousCohomology 1 B.pointRep) =
      ((continuousCohomologyFunctor _ _ 1).map (pointRepMap φ)).hom
        (x : continuousCohomology 1 A.pointRep) :=
  ContinuousCohomology.coe_tateShafarevichMap _ _ _ x

@[simp]
theorem shaMap_id : shaMap (𝟙 A) = .id A.sha := by
  rw [shaMap, pointRepMap_id]
  exact ContinuousCohomology.tateShafarevichMap_id _ _ _

/-- `Sha` is functorial in the abelian variety. -/
theorem shaMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    shaMap (φ ≫ ψ) = (shaMap ψ).comp (shaMap φ) := by
  rw [shaMap, pointRepMap_comp]
  exact ContinuousCohomology.tateShafarevichMap_comp _ _ _ _

/-- The product of two homomorphisms in the pointwise group law induces the sum of their maps on
`Sha`. -/
@[simp]
theorem shaMap_mul (φ ψ : A ⟶ B) : shaMap (φ * ψ) = shaMap φ + shaMap ψ := by
  rw [shaMap, pointRepMap_mul]
  exact ContinuousCohomology.tateShafarevichMap_add _ _ _ _

/-- The trivial homomorphism induces the zero map on `Sha`. -/
@[simp]
theorem shaMap_one : shaMap (1 : A ⟶ B) = 0 := by
  rw [shaMap, pointRepMap_one]
  exact ContinuousCohomology.tateShafarevichMap_zero _ _

/-- **The endomorphism `[n]` acts on `Sha(A/K)` as multiplication by `n`.** -/
@[simp]
theorem shaMap_mulBy (n : ℤ) (x : A.sha) : shaMap (mulBy A n) x = n • x :=
  Subtype.ext <| by
    rw [coe_shaMap, pointRepMap_mulBy, Functor.map_zsmul, CategoryTheory.Functor.map_id,
      TopModuleCat.hom_zsmul, AddSubgroup.coe_zsmul]
    exact congrArg (fun y : continuousCohomology 1 A.pointRep ↦ n • y)
      (ConcreteCategory.id_apply (x : continuousCohomology 1 A.pointRep))

/-- **The trivial abelian variety has trivial Tate–Shafarevich group.** -/
instance uniqueShaTrivial : Unique (trivial K).sha where
  default := 0
  uniq x := Subtype.ext <| by
    obtain ⟨y, hy⟩ := (trivial K).pointRepH1Equiv.surjective (x : continuousCohomology 1 _)
    rw [← hy, Subsingleton.elim y 0, map_zero]
    exact (AddSubgroup.coe_zero _).symm

end TauCeti.AlgebraicGeometry.AbelianVariety
