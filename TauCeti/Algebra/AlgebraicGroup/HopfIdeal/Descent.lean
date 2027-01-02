/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Free
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.LinearAlgebra.TensorProduct.FiniteExtension
import TauCeti.RingTheory.TensorProduct.FieldOfDefinition
import TauCeti.RingTheory.TensorProduct.Maps
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Descent of Hopf ideals

A closed subgroup of an affine group over a field `k` is cut out by a Hopf ideal of the coordinate
Hopf algebra `H`. This file identifies the Hopf ideals of a scalar extension `L ⊗[k] H` that come
from Hopf ideals of `H`, that is, the closed subgroups of the base-changed group that are defined
over `k`.

A Hopf ideal of a scalar extension descends as soon as its underlying ideal does. This is the
descent step for closed subgroups characterized geometrically, such as the unipotent radical. So
every Hopf ideal descends when the ground-field map is surjective. This applies to an algebraic
extension of an algebraically closed field and allows geometric subgroup conditions to be checked
over that field itself. For the same reason, a closed subgroup over an algebraic extension which is
cut out by finitely many equations is defined over a finite subextension, over which the
coefficients of the equations lie.

Let a group `G` act on a field `L` with fixed field `k`. Then a Hopf ideal of `L ⊗[k] H` descends
exactly when it is fixed by `G`, because the same holds for ideals
(`Ideal.map_comap_includeRight_eq_of_forall_smul_mem`). For a single automorphism with fixed field
`k`, such as a Frobenius, it is enough that the automorphism carries the Hopf ideal into itself
(`Ideal.map_comap_includeRight_eq_of_forall_algEquiv_smul_mem`).

In particular, let `L / k` be a field extension whose automorphism group `Gal(L / k)` has fixed
field `k` (`Algebra.IsInvariant k L Gal(L/k)`): a Galois extension, possibly infinite, or for
instance an algebraically closed field over a perfect subfield, which may be transcendental
(`TauCeti.IsAlgClosed.isGaloisGroup`). A Hopf ideal of `L ⊗[k] H` descends exactly when it is
Galois-stable, that is, stable under the action of `Gal(L / k)` on the scalar factor. The descended
Hopf ideal is unique, consists of the elements `h` with `1 ⊗ h` in the given ideal, and is the
coefficient Hopf ideal in any basis of `L`. This applies to an algebraic closure of a perfect field,
which is Galois.

## Main declarations

* `TauCeti.CommHopfAlgCat.exists_baseChangeHopfIdeal_eq_iff_exists_map_eq`: if `k → K` is pure, a
  Hopf ideal of `K ⊗[k] H` descends to `H` as soon as its underlying ideal does.
* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_surjective`: every Hopf ideal descends along a
  surjective map of ground fields.
* `TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff_of_isInvariant`: if a group `G`
  acts on `L` with fixed field `k`, the base-changed Hopf ideals are exactly those fixed by `G`,
  each descending uniquely.
* `Module.Basis.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem`: a Galois-stable Hopf
  ideal is the base change of its coefficient Hopf ideal.
* `Module.Basis.mem_coefficientHopfIdeal_iff_of_forall_map_mem`: that coefficient Hopf ideal
  consists of the elements `h` with `1 ⊗ h` in the Galois-stable Hopf ideal.
* `TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff`: along such an extension, the
  base-changed Hopf ideals are exactly the Galois-stable ones, each descending uniquely.
* `TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff_of_forall_apply_eq_imp_mem_range`:
  stability under a single automorphism with fixed field `k`, for instance a Frobenius, is enough.
* `TauCeti.CommHopfAlgCat.exists_mapScalarsHopfIdeal_eq_iff_exists_map_eq`: along a pure
  homomorphism `S → S'` of `k`-algebras, a Hopf ideal of `S' ⊗[k] H` descends to `S ⊗[k] H` as soon
  as its underlying ideal does.
* `TauCeti.CommHopfAlgCat.exists_finiteDimensional_mapScalarsHopfIdeal_toAlgHom_eq`: a finitely
  generated Hopf ideal over an algebraic extension is defined over a finite subextension.
* `TauCeti.CommHopfAlgCat.exists_mapScalarsHopfIdeal_toAlgHom_eq`: if a single automorphism of `Ω`
  has fixed field `E`, then a Hopf ideal of `Ω ⊗[k] H` which it carries into itself descends to
  `E ⊗[k] H`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §AG.14.
* J. S. Milne, *Algebraic Groups* (2017), Appendix A.
-/

public section

open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w x

section Pure

/-- **Descent of Hopf ideals is descent of ideals.** Let `k → K` be pure, for instance an extension
of fields or faithfully flat. A Hopf ideal of `K ⊗[k] H` is the base change of a Hopf ideal of `H`
as soon as its underlying ideal is the extension of some ideal of `H`. -/
theorem exists_baseChangeHopfIdeal_eq_iff_exists_map_eq {k : Type u} {K : Type w} [CommRing k]
    [CommRing K] [Algebra k K] {H : _root_.CommHopfAlgCat.{v} k} (hK : (algebraMap k K).IsPure)
    {I : HopfIdeal K (K ⊗[k] H)} :
    (∃ J : HopfIdeal k H, baseChangeHopfIdeal (K := K) J = I) ↔
      ∃ 𝔞 : Ideal H,
        𝔞.map (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) = I.toIdeal := by
  refine ⟨fun ⟨J, hJ⟩ ↦ ⟨J.toIdeal, by rw [← hJ, baseChangeHopfIdeal_toIdeal]⟩, fun ⟨𝔞, h𝔞⟩ ↦ ?_⟩
  -- `I` is also the extension of its contraction to `H`, which is a Hopf ideal
  let I₀ : Ideal H := I.toIdeal.comap
    ((Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) : H →+* K ⊗[k] H)
  have hI₀ : I₀.map (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) = I.toIdeal :=
    le_antisymm Ideal.map_comap_le
      (h𝔞.ge.trans (Ideal.map_mono (Ideal.map_le_iff_le_comap.mp h𝔞.le)))
  have hmem {x : H} : x ∈ I₀ ↔ 1 ⊗ₜ[k] x ∈ I := by
    simp only [I₀, Ideal.mem_comap, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      HopfIdeal.mem_toIdeal]
  have hcomul (x : H) (hx : x ∈ I₀) : Coalgebra.comul (R := k) x ∈
      Ideal.leftTensorIdeal (R := k) (B := H) I₀ ⊔ Ideal.rightTensorIdeal (R := k) (A := H) I₀ := by
    have h := map_comul_mem_map_includeRight hI₀.ge (hmem.mp hx)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply] at h
    rw [← (hK.includeRight_tensorProduct (H ⊗[k] H)).comap_map_eq_self (_ ⊔ _),
      Ideal.mem_comap, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    exact h
  have hcounit (x : H) (hx : x ∈ I₀) : Coalgebra.counit (R := k) x = 0 := by
    have h := I.counit_eq_zero (hmem.mp hx)
    rw [TensorProduct.counit_tmul, CommSemiring.counit_apply] at h
    exact hK.injective (by rw [map_zero, Algebra.algebraMap_eq_smul_one, h])
  have hantipode (x : H) (hx : x ∈ I₀) : HopfAlgebra.antipode k x ∈ I₀ := by
    have h := I.antipode_mem (hmem.mp hx)
    rwa [TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul,
      HopfAlgebra.antipode_one, ← hmem] at h
  let J := HopfIdeal.ofIdeal I₀ hcomul hcounit hantipode
  have hJ : J.toIdeal = I₀ := Ideal.ext fun _ ↦ HopfIdeal.mem_toIdeal.trans HopfIdeal.mem_ofIdeal
  refine ⟨J, HopfIdeal.ext fun y ↦ ?_⟩
  rw [← HopfIdeal.mem_toIdeal, baseChangeHopfIdeal_toIdeal, hJ, hI₀, HopfIdeal.mem_toIdeal]

/-- Let `f : S → S'` be a pure homomorphism of `k`-algebras, for instance an extension of fields. A
Hopf ideal of `S' ⊗[k] H` is the base change along `f` of a Hopf ideal of `S ⊗[k] H` as soon as its
underlying ideal is the extension of some ideal of `S ⊗[k] H`. -/
theorem exists_mapScalarsHopfIdeal_eq_iff_exists_map_eq {k : Type u} [CommRing k]
    {H : _root_.CommHopfAlgCat.{v} k} {S : Type w} {S' : Type x} [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] {f : S →ₐ[k] S'} (hf : f.toRingHom.IsPure)
    {I : HopfIdeal S' (S' ⊗[k] H)} :
    (∃ J : HopfIdeal S (S ⊗[k] H), mapScalarsHopfIdeal f J = I) ↔
      ∃ 𝔞 : Ideal (S ⊗[k] H),
        𝔞.map (Algebra.TensorProduct.map f (AlgHom.id k H)) = I.toIdeal := by
  refine ⟨fun ⟨J, hJ⟩ ↦ ⟨J.toIdeal, by rw [← hJ, mapScalarsHopfIdeal_toIdeal]⟩, fun ⟨𝔞, h𝔞⟩ ↦ ?_⟩
  let _ : Algebra S S' := f.toRingHom.toAlgebra
  have : IsScalarTower k S S' := .of_algHom f
  have hs (s : S) : algebraMap S S' s = f s := f.algebraMap_toAlgebra_apply s
  have hf' : IsScalarTower.toAlgHom k S S' = f := AlgHom.ext hs
  rw [← RingHom.algebraMap_toAlgebra f.toRingHom] at hf
  have h :=
    TauCeti.Bialgebra.TensorProduct.comap_baseChangeTowerBialgEquiv_map_tensorProductMap k S H S' 𝔞
  rw [hf'] at h
  refine (exists_congr fun J ↦ mapScalarsHopfIdeal_eq_iff_baseChangeHopfIdeal_eq _ hs).mpr
    ((exists_baseChangeHopfIdeal_eq_iff_exists_map_eq (H := baseChange (K := S) H) hf).mpr ⟨𝔞, ?_⟩)
  rw [HopfIdeal.comapOfSurjective_toIdeal, ← h𝔞, h]

end Pure

section Surjective

variable {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K]
variable {H : _root_.CommHopfAlgCat.{v} k}

/-- Every Hopf ideal descends along a surjective map of ground fields. -/
theorem baseChangeHopfIdeal_surjective (h : Function.Surjective (algebraMap k K)) :
    Function.Surjective (baseChangeHopfIdeal (H := H) (K := K)) := fun I ↦
  (exists_baseChangeHopfIdeal_eq_iff_exists_map_eq
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).isPure).mpr
    ⟨_, Ideal.map_comap_of_surjective _
      (Algebra.TensorProduct.includeRight_surjective H h) I.toIdeal⟩

end Surjective

section Group

variable {k : Type u} {L : Type w} [Field k] [Field L] [Algebra k L]
variable {H : _root_.CommHopfAlgCat.{v} k}

/-- **Descent of Hopf ideals along a group action.** Let a group `G` act on the field `L` over `k`
with fixed field `k`. A Hopf ideal of `L ⊗[k] H` is the base change of a Hopf ideal of `H` exactly
when it is fixed by base change along every element of `G`, and that Hopf ideal of `H` is then
unique. -/
theorem existsUnique_baseChangeHopfIdeal_eq_iff_of_isInvariant (G : Type*) [Group G]
    [MulSemiringAction G L] [SMulCommClass G k L] [Algebra.IsInvariant k L G]
    (I : HopfIdeal L (L ⊗[k] H)) :
    (∃! J : HopfIdeal k H, baseChangeHopfIdeal (K := L) J = I) ↔
      ∀ g : G, mapScalarsHopfIdeal (MulSemiringAction.toAlgHom k L g) I = I := by
  refine ⟨?_, fun hI ↦ ?_⟩
  · rintro ⟨J, rfl, -⟩ g
    exact mapScalarsHopfIdeal_baseChangeHopfIdeal _ J
  have : SMulCommClass k G L := .symm _ _ _
  have hsmul (g : G) (x : L ⊗[k] H) :
      Algebra.TensorProduct.map (MulSemiringAction.toAlgHom k L g) (AlgHom.id k H) x = g • x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, smul_add, hx, hy]
    | tmul l h => simp [TensorProduct.smul_tmul']
  obtain ⟨J, hJ⟩ := (exists_baseChangeHopfIdeal_eq_iff_exists_map_eq
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).isPure).mpr
      ⟨_, I.toIdeal.map_comap_includeRight_eq_of_forall_smul_mem G fun g x hx ↦ by
        rw [HopfIdeal.mem_toIdeal] at hx ⊢
        rw [← hsmul, ← hI g]
        exact map_mem_mapScalarsHopfIdeal _ hx⟩
  exact ⟨J, hJ, fun J' hJ' ↦ baseChangeHopfIdeal_injective (hJ'.trans hJ.symm)⟩

end Group

section Galois

variable {k : Type u} {L : Type w} [Field k] [Field L] [Algebra k L]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
variable {H : _root_.CommHopfAlgCat.{v} k}

/-- **Descent of Hopf ideals.** Along a field extension `L / k` whose automorphism group has fixed
field `k`, for instance a Galois extension, a Hopf ideal of `L ⊗[k] H` stable under the
scalar-factor action of the automorphisms is the base change of its coefficient Hopf ideal in any
basis of `L`. -/
theorem _root_.Module.Basis.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem
    {κ : Type*} [DecidableEq κ] (b : Module.Basis κ k L)
    (I : HopfIdeal L (baseChange (K := L) H))
    (hI : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ I, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ I) :
    baseChangeHopfIdeal (K := L) (b.coefficientHopfIdeal I) = I := by
  obtain ⟨J, rfl⟩ := (exists_baseChangeHopfIdeal_eq_iff_exists_map_eq
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).isPure).mpr
      ⟨_, I.toIdeal.map_comap_includeRight_eq_of_forall_smul_mem (L ≃ₐ[k] L) fun σ x hx ↦ by
        rw [HopfIdeal.mem_toIdeal] at hx ⊢
        rw [← ScalarAut.tensorProductMap_eq_smul]
        exact hI σ x hx⟩
  rw [b.coefficientHopfIdeal_baseChangeHopfIdeal]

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
  have hσ (σ : L ≃ₐ[k] L) : MulSemiringAction.toAlgHom k L σ = (σ : L →ₐ[k] L) :=
    AlgHom.ext fun x ↦ AlgEquiv.smul_def σ x
  simpa only [hσ] using existsUnique_baseChangeHopfIdeal_eq_iff_of_isInvariant (L ≃ₐ[k] L) I

end Galois

section FiniteExtension

/-- **A finitely generated Hopf ideal over an algebraic extension is defined over a finite
extension.** Let `Ω / k` be an algebraic extension of fields. Every finitely generated Hopf ideal of
`Ω ⊗[k] H` is the base change of a Hopf ideal of `L ⊗[k] H`, for some finite subextension `L` of
`Ω / k`. If `H` is of finite type over `k`, this applies to every Hopf ideal of `Ω ⊗[k] H`. -/
theorem exists_finiteDimensional_mapScalarsHopfIdeal_toAlgHom_eq {k : Type u} [Field k]
    {H : _root_.CommHopfAlgCat.{v} k} {Ω : Type w} [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    {I : HopfIdeal Ω (Ω ⊗[k] H)} (hI : I.toIdeal.FG) :
    ∃ (L : IntermediateField k Ω) (_ : FiniteDimensional k L) (J : HopfIdeal L (L ⊗[k] H)),
      mapScalarsHopfIdeal (IsScalarTower.toAlgHom k L Ω) J = I := by
  obtain ⟨s, hs⟩ := hI
  obtain ⟨L, hL, hsL⟩ :=
    Set.exists_finiteDimensional_intermediateField_subset_range_rTensor _ s.finite_toSet
  rw [← AlgHom.coe_range_map_id_eq_range_rTensor] at hsL
  obtain ⟨𝔞, h𝔞⟩ := Ideal.descendsTo_iff_exists_map.mp (Ideal.descendsTo_span hsL)
  have hL' : (IsScalarTower.toAlgHom k L Ω).toRingHom.IsPure := by
    rw [AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom]
    exact (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).isPure
  exact ⟨L, hL, (exists_mapScalarsHopfIdeal_eq_iff_exists_map_eq hL').mpr ⟨𝔞, h𝔞.trans hs⟩⟩

end FiniteExtension

section Automorphism

/-- Let `σ` be an automorphism of `L` over `k` with fixed field `k`, for instance the Frobenius of
an algebraic closure of a finite field `k`. A Hopf ideal of `L ⊗[k] H` is the base change of a Hopf
ideal of `H`, which is then unique, exactly when it contains its base change along the single
automorphism `σ`. It is then equal to that base change, by
`mapScalarsHopfIdeal_baseChangeHopfIdeal`. -/
theorem existsUnique_baseChangeHopfIdeal_eq_iff_of_forall_apply_eq_imp_mem_range {k : Type u}
    {L : Type w} [Field k] [Field L] [Algebra k L] {H : _root_.CommHopfAlgCat.{v} k} {σ : L ≃ₐ[k] L}
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap k L))
    (I : HopfIdeal L (baseChange (K := L) H)) :
    (∃! J : HopfIdeal k H, baseChangeHopfIdeal (K := L) J = I) ↔
      mapScalarsHopfIdeal (σ : L →ₐ[k] L) I ≤ I := by
  refine ⟨?_, fun hI ↦ ?_⟩
  · rintro ⟨J, rfl, -⟩
    exact (mapScalarsHopfIdeal_baseChangeHopfIdeal _ J).le
  obtain ⟨J, hJ⟩ := (exists_baseChangeHopfIdeal_eq_iff_exists_map_eq
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).isPure).mpr
      ⟨_, I.toIdeal.map_comap_includeRight_eq_of_forall_algEquiv_smul_mem hσ fun x hx ↦ by
        rw [HopfIdeal.mem_toIdeal] at hx ⊢
        rw [← ScalarAut.algebraTensorProductMap_eq_smul]
        exact hI (map_mem_mapScalarsHopfIdeal _ hx)⟩
  exact ⟨J, hJ, fun J' hJ' ↦ baseChangeHopfIdeal_injective (hJ'.trans hJ.symm)⟩

/-- **Descent of Hopf ideals along one automorphism.** Let `H` be a Hopf algebra over `k`, let
`Ω / E` be an extension of fields over `k`, and let `φ` be an automorphism of `Ω` with fixed field
`E`, for instance a Frobenius. A Hopf ideal of `Ω ⊗[k] H` which contains its base change along `φ`
is the base change of a Hopf ideal of `E ⊗[k] H`. In particular, it is then fixed by base change
along `φ`. -/
theorem exists_mapScalarsHopfIdeal_toAlgHom_eq {k : Type u} [CommRing k]
    {H : _root_.CommHopfAlgCat.{v} k} {E : Type w} {Ω : Type x} [Field E] [Field Ω] [Algebra k E]
    [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] {φ : Ω ≃ₐ[E] Ω}
    (hφ : ∀ x, φ x = x → x ∈ Set.range (algebraMap E Ω))
    {I : HopfIdeal Ω (baseChange (K := Ω) H)}
    (hI : mapScalarsHopfIdeal ((φ : Ω →ₐ[E] Ω).restrictScalars k) I ≤ I) :
    ∃ J : HopfIdeal E (baseChange (K := E) H),
      mapScalarsHopfIdeal (IsScalarTower.toAlgHom k E Ω) J = I := by
  let t := TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k E H Ω
  have ht : Function.Surjective t.toBialgHom := by
    simpa only [BialgEquiv.coe_toBialgHom] using EquivLike.surjective t
  -- `I`, read in `Ω ⊗[E] (E ⊗[k] H)`
  let I' : HopfIdeal Ω (baseChange (K := Ω) (baseChange (K := E) H)) :=
    I.comapOfSurjective t.toBialgHom ht
  have hmem (x : Ω ⊗[E] (E ⊗[k] H)) : x ∈ I' ↔ t x ∈ I := by
    rw [HopfIdeal.mem_comapOfSurjective, BialgEquiv.coe_toBialgHom]
  have htφ (x : Ω ⊗[E] (E ⊗[k] H)) :
      t (Algebra.TensorProduct.map (φ : Ω →ₐ[E] Ω) (AlgHom.id E (E ⊗[k] H)) x) =
        Algebra.TensorProduct.map ((φ : Ω →ₐ[E] Ω).restrictScalars k) (AlgHom.id k H) (t x) := by
    refine EquivLike.injective t.symm ?_
    have h := TensorProduct.baseChangeTowerBialgEquiv_symm_map k E H Ω (φ : Ω →ₐ[E] Ω) (t x)
    rw [BialgEquiv.symm_apply_apply] at h ⊢
    exact h.symm
  have hI' : mapScalarsHopfIdeal (φ : Ω →ₐ[E] Ω) I' ≤ I' :=
    mapScalarsHopfIdeal_le_iff.mpr fun x hx ↦ by
      rw [hmem] at hx ⊢
      rw [htφ]
      exact hI (map_mem_mapScalarsHopfIdeal _ hx)
  obtain ⟨J, hJ, -⟩ :=
    (existsUnique_baseChangeHopfIdeal_eq_iff_of_forall_apply_eq_imp_mem_range hφ I').mpr hI'
  exact ⟨J, (mapScalarsHopfIdeal_eq_iff_baseChangeHopfIdeal_eq _
    fun x ↦ (IsScalarTower.toAlgHom_apply k E Ω x).symm).mpr hJ⟩

end Automorphism

end TauCeti.CommHopfAlgCat
