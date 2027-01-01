/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Free
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.TensorProduct.Galois
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Descent of Hopf ideals

A closed subgroup of an affine group over a field `k` is cut out by a Hopf ideal of the coordinate
Hopf algebra `H`. This file identifies the Hopf ideals of a scalar extension `L ⊗[k] H` that come
from Hopf ideals of `H`, that is, the closed subgroups of the base-changed group that are defined
over `k`.

When the ground-field map is surjective, every Hopf ideal after scalar extension comes from a Hopf
ideal over the original field. The coefficient Hopf ideal for the one-element basis supplies the
descent. This applies to an algebraic extension of an algebraically closed field and allows
geometric subgroup conditions to be checked over that field itself.

Let `L / k` be a field extension whose automorphism group `Gal(L / k)` has fixed field `k`
(`Algebra.IsInvariant k L Gal(L/k)`): a Galois extension, possibly infinite, or for instance an
algebraically closed field over a perfect subfield, which may be transcendental
(`TauCeti.IsAlgClosed.isGaloisGroup`). A Hopf ideal of `L ⊗[k] H` descends exactly when it is
Galois-stable, that is, stable under the action of `Gal(L / k)` on the scalar factor. The descended
Hopf ideal is unique, consists of the elements `h` with `1 ⊗ h` in the given ideal, and is the
coefficient Hopf ideal in any basis of `L`. Descent of subspaces along `L / k`
(`Submodule.baseChange_comap_eq_of_forall_map_mem`) supplies the underlying ideal, and the
coefficient Hopf ideal supplies the Hopf structure without rechecking it. This is the descent step
for closed subgroups characterized geometrically, such as the unipotent radical, over a perfect
field, whose algebraic closure is Galois.

## Main declarations

* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_surjective`: every Hopf ideal descends along a
  surjective map of ground fields.
* `Module.Basis.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem`: a Galois-stable Hopf
  ideal is the base change of its coefficient Hopf ideal.
* `Module.Basis.mem_coefficientHopfIdeal_iff_of_forall_map_mem`: that coefficient Hopf ideal
  consists of the elements `h` with `1 ⊗ h` in the Galois-stable Hopf ideal.
* `TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff`: along such an extension, the
  base-changed Hopf ideals are exactly the Galois-stable ones, each descending uniquely.
* `TauCeti.CommHopfAlgCat.exists_mapScalarsHopfIdeal_toAlgHom_eq`: if a single automorphism of `Ω`
  has fixed field `E`, then a Hopf ideal of `Ω ⊗[k] H` fixed by it descends to `E ⊗[k] H`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §AG.14.
* J. S. Milne, *Algebraic Groups* (2017), Appendix A.
-/

public section

open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w x

section Surjective

variable {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K]
variable {H : _root_.CommHopfAlgCat.{v} k}

/-- Every Hopf ideal descends along a surjective map of ground fields. -/
theorem baseChangeHopfIdeal_surjective (h : Function.Surjective (algebraMap k K)) :
    Function.Surjective (baseChangeHopfIdeal (H := H) (K := K)) := by
  classical
  let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K)
    ⟨(algebraMap k K).injective, h⟩
  let b := (Module.Basis.singleton Unit k).map e.toLinearEquiv
  have hb (j : Unit) : b j = 1 := by
    simp only [b, Module.Basis.map_apply, Module.Basis.singleton_apply,
      AlgEquiv.toLinearEquiv_apply, map_one]
  have coefficient_one_tmul (x : H) (j : Unit) :
      TensorProduct.equivFinsuppOfBasisLeft b (1 ⊗ₜ[k] x) j = x := by
    rw [← hb j, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    simp
  intro I
  refine ⟨b.coefficientHopfIdeal I, le_antisymm ?_ ?_⟩
  · rw [← HopfIdeal.toIdeal_le_toIdeal, baseChangeHopfIdeal_toIdeal,
      Ideal.map_le_iff_le_comap, Module.Basis.coefficientHopfIdeal_toIdeal_le_iff]
    intro z hz j
    obtain ⟨x, rfl⟩ := Algebra.TensorProduct.includeRight_surjective (T := H) h z
    simpa only [Ideal.mem_comap, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      coefficient_one_tmul, HopfIdeal.mem_toIdeal] using hz
  · exact (b.coefficientHopfIdeal_le_iff_le_baseChangeHopfIdeal I _).mp le_rfl

end Surjective

section Galois

variable {k : Type u} {L : Type w} [Field k] [Field L] [Algebra k L]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
variable {H : _root_.CommHopfAlgCat.{v} k}

/-- For a Hopf ideal `I` of `L ⊗[k] H` stable under the automorphisms of `L / k`, every
coefficient `c` of an element of `I`, in a basis of `L`, satisfies `1 ⊗ c ∈ I`. -/
private theorem one_tmul_equivFinsuppOfBasisLeft_mem {κ : Type*} [DecidableEq κ]
    (b : Module.Basis κ k L) (I : HopfIdeal L (baseChange (K := L) H))
    (hI : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ I, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ I)
    {z : L ⊗[k] H} (hz : z ∈ I) (j : κ) :
    1 ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z j ∈ I := by
  let W : Submodule L (L ⊗[k] H) := I.toIdeal.restrictScalars L
  let p := (W.restrictScalars k).comap (TensorProduct.mk k L H 1)
  have hz : z ∈ p.baseChange L := by
    rw [W.baseChange_comap_eq_of_forall_map_mem hI]
    exact HopfIdeal.mem_toIdeal.mpr hz
  obtain ⟨y, rfl⟩ := hz
  -- The coefficients of an element of `p.baseChange L` lie in `p`.
  have hy := b.equivFinsuppOfBasisLeft_lTensor_apply p.subtype y j
  exact HopfIdeal.mem_toIdeal.mp (hy ▸ (TensorProduct.equivFinsuppOfBasisLeft b y j).property)

/-- **Descent of Hopf ideals.** Along a field extension `L / k` whose automorphism group has fixed
field `k`, for instance a Galois extension, a Hopf ideal of `L ⊗[k] H` stable under the
scalar-factor action of the automorphisms is the base change of its coefficient Hopf ideal in any
basis of `L`. -/
theorem _root_.Module.Basis.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem
    {κ : Type*} [DecidableEq κ] (b : Module.Basis κ k L)
    (I : HopfIdeal L (baseChange (K := L) H))
    (hI : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ I, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ I) :
    baseChangeHopfIdeal (K := L) (b.coefficientHopfIdeal I) = I := by
  refine le_antisymm ?_ ((b.coefficientHopfIdeal_le_iff_le_baseChangeHopfIdeal I _).mp le_rfl)
  rw [← HopfIdeal.toIdeal_le_toIdeal, baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap,
    b.coefficientHopfIdeal_toIdeal_le_iff]
  intro z hz j
  exact HopfIdeal.mem_toIdeal.mpr (one_tmul_equivFinsuppOfBasisLeft_mem b I hI hz j)

/-- Along a field extension `L / k` whose automorphism group has fixed field `k`, the Hopf ideal
descended from a Hopf ideal `I` of `L ⊗[k] H` stable under the automorphisms consists of the
elements `h` of `H` with `1 ⊗ h ∈ I`. -/
theorem _root_.Module.Basis.mem_coefficientHopfIdeal_iff_of_forall_map_mem
    {κ : Type*} [DecidableEq κ] (b : Module.Basis κ k L)
    (I : HopfIdeal L (baseChange (K := L) H))
    (hI : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ I, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ I)
    (h : H) : h ∈ b.coefficientHopfIdeal I ↔ 1 ⊗ₜ[k] h ∈ I := by
  conv_rhs => rw [← b.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem I hI,
    one_tmul_mem_baseChangeHopfIdeal_iff]

/-- Along a field extension `L / k` whose automorphism group has fixed field `k`, for instance a
Galois extension, a Hopf ideal of `L ⊗[k] H` is the base change of a Hopf ideal of `H` exactly when
it is fixed by the base change `mapScalarsHopfIdeal` along every automorphism,
and that Hopf ideal of `H` is then unique. Geometrically, a closed subgroup of the base-changed
group is defined over `k` exactly when it is stable under `Gal(L / k)`. -/
theorem existsUnique_baseChangeHopfIdeal_eq_iff (I : HopfIdeal L (baseChange (K := L) H)) :
    (∃! J : HopfIdeal k H, baseChangeHopfIdeal (K := L) J = I) ↔
      ∀ σ : L ≃ₐ[k] L, mapScalarsHopfIdeal (σ : L →ₐ[k] L) I = I := by
  constructor
  · rintro ⟨J, rfl, -⟩ σ
    exact mapScalarsHopfIdeal_baseChangeHopfIdeal (σ : L →ₐ[k] L) J
  · intro hI
    classical
    let b := Module.Free.chooseBasis k L
    have hmem (σ : L ≃ₐ[k] L) (x) (hx : x ∈ I) :
        TensorProduct.map σ.toLinearMap LinearMap.id x ∈ I := by
      have h := map_mem_mapScalarsHopfIdeal (σ : L →ₐ[k] L) hx
      rw [hI σ] at h
      -- as functions, a tensor product of algebra maps is that of the linear maps by definition
      exact h
    have hb := b.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem I hmem
    exact ⟨b.coefficientHopfIdeal I, hb, fun J hJ ↦
      baseChangeHopfIdeal_injective (hJ.trans hb.symm)⟩

end Galois

section Automorphism

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k}
variable {E : Type w} {Ω : Type x} [Field E] [Field Ω] [Algebra k E] [Algebra k Ω] [Algebra E Ω]
  [IsScalarTower k E Ω]

/-- **Descent of Hopf ideals along one automorphism.** Let `H` be a Hopf algebra over `k`, let
`Ω / E` be an extension of fields over `k`, and let `φ` be an automorphism of `Ω` with fixed field
`E`, for instance a Frobenius. A Hopf ideal of `Ω ⊗[k] H` which is fixed by base change along `φ`
is the base change of a Hopf ideal of `E ⊗[k] H`. -/
theorem exists_mapScalarsHopfIdeal_toAlgHom_eq {φ : Ω ≃ₐ[E] Ω}
    (hφ : ∀ x, φ x = x → x ∈ Set.range (algebraMap E Ω))
    {I : HopfIdeal Ω (baseChange (K := Ω) H)}
    (hI : mapScalarsHopfIdeal ((φ : Ω →ₐ[E] Ω).restrictScalars k) I = I) :
    ∃ J : HopfIdeal E (baseChange (K := E) H),
      mapScalarsHopfIdeal (IsScalarTower.toAlgHom k E Ω) J = I := by
  have : Algebra.IsInvariant E Ω (Ω ≃ₐ[E] Ω) := ⟨fun x hx ↦ hφ x (hx φ)⟩
  let t := TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k E H Ω
  have ht : Function.Surjective t.toBialgHom := by
    simpa only [BialgEquiv.coe_toBialgHom] using EquivLike.surjective t
  -- `I`, read in `Ω ⊗[E] (E ⊗[k] H)`
  let I' : HopfIdeal Ω (baseChange (K := Ω) (baseChange (K := E) H)) :=
    I.comapOfSurjective t.toBialgHom ht
  let W : Submodule Ω (Ω ⊗[E] (E ⊗[k] H)) := I'.toIdeal.restrictScalars Ω
  have htφ (x : Ω ⊗[E] (E ⊗[k] H)) : t (φ • x) =
      Algebra.TensorProduct.map ((φ : Ω →ₐ[E] Ω).restrictScalars k) (AlgHom.id k H) (t x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s y =>
      induction y using TensorProduct.inductionOn with
      | tmul e h => simp [t]
      | add y z hy hz =>
        rw [TensorProduct.tmul_add, TauCeti.ScalarAut.smul_add_tensor, map_add, map_add, map_add,
          hy, hz]
    | add x y hx hy => rw [TauCeti.ScalarAut.smul_add_tensor, map_add, map_add, map_add, hx, hy]
  have hmemW (x : Ω ⊗[E] (E ⊗[k] H)) : x ∈ W ↔ t x ∈ I := by
    rw [Submodule.restrictScalars_mem, HopfIdeal.mem_toIdeal, HopfIdeal.mem_comapOfSurjective,
      BialgEquiv.coe_toBialgHom]
  have hW := W.baseChange_comap_eq_of_forall_algEquiv_smul_mem hφ fun x hx ↦ by
    rw [hmemW, htφ, ← hI]
    exact map_mem_mapScalarsHopfIdeal _ ((hmemW x).mp hx)
  classical
  let b := Module.Free.chooseBasis E Ω
  have hWσ := W.existsUnique_baseChange_eq_iff_forall_map_mem.mp
    ⟨_, hW, fun p hp ↦ Submodule.baseChange_injective (hp.trans hW.symm)⟩
  have hb : baseChangeHopfIdeal (K := Ω) (b.coefficientHopfIdeal I') = I' :=
    b.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem I' fun σ x hx ↦
      HopfIdeal.mem_toIdeal.mp (hWσ σ x (HopfIdeal.mem_toIdeal.mpr hx))
  refine ⟨b.coefficientHopfIdeal I',
    (HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff t.toBialgHom ht).mp ?_⟩
  rw [comapOfSurjective_mapScalarsHopfIdeal _ fun _ ↦ rfl, hb]

end Automorphism

end TauCeti.CommHopfAlgCat
