/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Free
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.TensorProduct.Galois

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

Along a Galois extension `L / k`, possibly infinite, a Hopf ideal of `L ⊗[k] H` descends exactly
when it is stable under the action of `Gal(L / k)` on the scalar factor. The descended Hopf ideal is
unique, consists of the elements `h` with `1 ⊗ h` in the given ideal, and is the coefficient Hopf
ideal in any basis of `L`. Galois descent of subspaces supplies the underlying ideal, and the
coefficient Hopf ideal supplies the Hopf structure without rechecking it. This is the descent step
for closed subgroups characterized geometrically, such as the unipotent radical, over a perfect
field, whose algebraic closure is Galois.

The last section carries this step out once for every such subgroup. A *radical family* assigns
to each affine group `G` of finite type over each field a closed subgroup `R(G)`, in such a way
that isomorphisms preserve it, `R(G)_L` is contained in `R(G_L)` for every field extension `L`,
and `R(G)` contains every closed subgroup of `G` whose base change is `R(G_L)`. The unipotent
radical and the solvable radical are radical families. For a radical family, `R(G_L)` is defined
over the ground field exactly when it is `R(G)_L`; this holds along surjective field maps because
every Hopf ideal descends, along Galois extensions because `R(G_L)` is Galois stable, and hence
along every separable algebraic extension, by passing to a separable closure.

## Main declarations

* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_surjective`: every Hopf ideal descends along a
  surjective map of ground fields.
* `Module.Basis.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem`: a Galois-stable Hopf
  ideal is the base change of its coefficient Hopf ideal.
* `Module.Basis.mem_coefficientHopfIdeal_iff_of_forall_map_mem`: that coefficient Hopf ideal
  consists of the elements `h` with `1 ⊗ h` in the Galois-stable Hopf ideal.
* `TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff`: along a Galois extension, the
  base-changed Hopf ideals are exactly the Galois-stable ones, each descending uniquely.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily`: the radical families of Hopf ideals.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.exists_baseChangeHopfIdeal_eq_iff`: the
  member of a radical family after a field extension descends exactly when it is the base change
  of the member over the ground field.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.mapBaseChangeHopfIdeal_eq`: algebra
  equivalences of extension fields preserve a radical family.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq`: a radical family
  commutes with separable algebraic field extensions.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §AG.14.
* J. S. Milne, *Algebraic Groups* (2017), Appendix A, and Propositions 19.1 and 19.9 for the
  solvable radical and the unipotent radical along a separable extension.
-/

public section

open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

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
    simpa only [Ideal.mem_comap, Algebra.TensorProduct.includeRight_apply,
      coefficient_one_tmul, HopfIdeal.mem_toIdeal] using hz
  · exact (b.coefficientHopfIdeal_le_iff_le_baseChangeHopfIdeal I _).mp le_rfl

end Surjective

section Galois

variable {k : Type u} {L : Type w} [Field k] [Field L] [Algebra k L] [IsGalois k L]
variable {H : _root_.CommHopfAlgCat.{v} k}

/-- For a Galois-stable Hopf ideal `I` of `L ⊗[k] H`, every coefficient `c` of an element of `I`,
in a basis of `L`, satisfies `1 ⊗ c ∈ I`. -/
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

/-- **Galois descent of Hopf ideals.** Along a Galois extension `L / k`, a Hopf ideal of
`L ⊗[k] H` stable under the scalar-factor Galois action is the base change of its coefficient Hopf
ideal in any basis of `L`. -/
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

/-- The Hopf ideal descended from a Galois-stable Hopf ideal `I` of `L ⊗[k] H` consists of the
elements `h` of `H` with `1 ⊗ h ∈ I`. -/
theorem _root_.Module.Basis.mem_coefficientHopfIdeal_iff_of_forall_map_mem
    {κ : Type*} [DecidableEq κ] (b : Module.Basis κ k L)
    (I : HopfIdeal L (baseChange (K := L) H))
    (hI : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ I, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ I)
    (h : H) : h ∈ b.coefficientHopfIdeal I ↔ 1 ⊗ₜ[k] h ∈ I := by
  conv_rhs => rw [← b.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem I hI,
    one_tmul_mem_baseChangeHopfIdeal_iff]

/-- Along a Galois extension `L / k`, a Hopf ideal of `L ⊗[k] H` is the base change of a Hopf ideal
of `H` exactly when it is fixed by the scalar-factor Galois transport `mapBaseChangeHopfIdeal`,
and that Hopf ideal of `H` is then unique. Geometrically, a closed subgroup of the base-changed
group is defined over `k` exactly when it is stable under `Gal(L / k)`. -/
theorem existsUnique_baseChangeHopfIdeal_eq_iff (I : HopfIdeal L (baseChange (K := L) H)) :
    (∃! J : HopfIdeal k H, baseChangeHopfIdeal (K := L) J = I) ↔
      ∀ σ : L ≃ₐ[k] L, mapBaseChangeHopfIdeal σ I = I := by
  constructor
  · rintro ⟨J, rfl, -⟩ σ
    exact mapBaseChangeHopfIdeal_baseChangeHopfIdeal σ J
  · intro hI
    classical
    let b := Module.Free.chooseBasis k L
    have hmem : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ I, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ I :=
      fun σ x hx ↦ hI σ ▸ (mem_mapBaseChangeHopfIdeal_map_iff σ I x).mpr hx
    have hb := b.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem I hmem
    exact ⟨b.coefficientHopfIdeal I, hb, fun J hJ ↦
      baseChangeHopfIdeal_injective (hJ.trans hb.symm)⟩

end Galois

end TauCeti.CommHopfAlgCat

namespace TauCeti.FiniteTypeCommHopfAlgCat

open CategoryTheory

universe u

/-- A family of Hopf ideals `R F H`, one for each finite-type commutative Hopf algebra `H` over
each field `F`, is a *radical family* when the closed subgroups `R(G)` it cuts out are preserved
by isomorphisms, satisfy `R(G)_L ≤ R(G_L)` for every field extension `L / F`, and contain every
closed subgroup of `G` whose base change to `L` is `R(G_L)`.

The inequalities are stated for the Hopf ideals, so they are the reverse of the inclusions of
closed subgroups. The unipotent radical and the solvable radical are radical families: each is
the largest closed subgroup satisfying conditions that are preserved by isomorphisms and
preserved and reflected by field extensions. -/
structure IsRadicalFamily
    (R : ∀ (F : Type u) [Field F] (H : FiniteTypeCommHopfAlgCat.{u, u} F), HopfIdeal F H) :
    Prop where
  /-- An isomorphism pulls the member for its target back to the member for its source. -/
  comapOfSurjective_eq {F : Type u} [Field F] {H H' : FiniteTypeCommHopfAlgCat.{u, u} F}
    (e : H ≅ H') :
    (R F H').comapOfSurjective (toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2 =
      R F H
  /-- The member after a field extension is contained in the base change of the member over the
  ground field. -/
  baseChange_le {F L : Type u} [Field F] [Field L] [Algebra F L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} F) :
    R L (baseChange (K := L) H) ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := L) (R F H)
  /-- The member over the ground field is contained in every Hopf ideal whose base change is the
  member after a field extension. -/
  le_of_baseChangeHopfIdeal_eq {F L : Type u} [Field F] [Field L] [Algebra F L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} F) (J : HopfIdeal F H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := L) J = R L (baseChange (K := L) H) → R F H ≤ J

namespace IsRadicalFamily

variable {R : ∀ (F : Type u) [Field F] (H : FiniteTypeCommHopfAlgCat.{u, u} F), HopfIdeal F H}
variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

/-- Along any field extension `K / k`, the member of a radical family for `K ⊗[k] H` descends to
a Hopf ideal over `k` if and only if it is the base change of the member for `H`. -/
theorem exists_baseChangeHopfIdeal_eq_iff (hR : IsRadicalFamily R)
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (∃ J : HopfIdeal k H,
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) J = R K (baseChange (K := K) H)) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) :=
  ⟨fun ⟨J, hJ⟩ ↦ le_antisymm
    ((CommHopfAlgCat.baseChangeHopfIdeal_mono (hR.le_of_baseChangeHopfIdeal_eq H J hJ)).trans_eq hJ)
    (hR.baseChange_le H), fun h ↦ ⟨R k H, h⟩⟩

/-- A radical family commutes with scalar extension along a surjective map of fields. -/
theorem baseChangeHopfIdeal_eq_of_surjective (hR : IsRadicalFamily R)
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (h : Function.Surjective (algebraMap k K)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) :=
  (hR.exists_baseChangeHopfIdeal_eq_iff H).mp
    (CommHopfAlgCat.baseChangeHopfIdeal_surjective (H := H.obj) h _)

/-- A `k`-algebra equivalence between extension fields transports the member of a radical family
over the source field to the member over the target field. -/
theorem mapBaseChangeHopfIdeal_eq (hR : IsRadicalFamily R) (e : K ≃ₐ[k] E)
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal e (R K (baseChange (K := K) H)) =
      R E (baseChange (K := E) H) := by
  let _ : Algebra K E := e.toRingHom.toAlgebra
  have _ : IsScalarTower k K E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  rw [mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e (fun _ ↦ rfl),
    hR.baseChangeHopfIdeal_eq_of_surjective _ e.surjective]
  exact hR.comapOfSurjective_eq (baseChangeTowerIso (E := K) k E H).symm

/-- A radical family commutes with base change along a Galois extension: its member over the
extension field is Galois stable, hence descends. -/
private theorem baseChangeHopfIdeal_eq_of_isGalois (hR : IsRadicalFamily R) [IsGalois k K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) :=
  (hR.exists_baseChangeHopfIdeal_eq_iff H).mp
    ((CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff (H := H.obj)
      (R K (baseChange (K := K) H))).mpr fun σ ↦ hR.mapBaseChangeHopfIdeal_eq σ H).exists

/-- **A radical family commutes with separable algebraic field extensions.** Both the ground
field and the extension field have the separable closure of the ground field as a Galois
extension, and faithful flatness reflects the resulting equality. -/
theorem baseChangeHopfIdeal_eq (hR : IsRadicalFamily R) [Algebra.IsSeparable k K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) := by
  let Ω := SeparableClosure k
  let ι : K →ₐ[k] Ω := IsSepClosed.lift
  let _ : Algebra K Ω := ι.toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois k K Ω
  apply CommHopfAlgCat.baseChangeHopfIdeal_injective (K := Ω)
  rw [baseChangeHopfIdeal_baseChangeHopfIdeal k Ω (E := K),
    hR.baseChangeHopfIdeal_eq_of_isGalois (K := Ω) H,
    hR.baseChangeHopfIdeal_eq_of_isGalois (K := Ω) (baseChange (K := K) H)]
  exact hR.comapOfSurjective_eq (baseChangeTowerIso (E := K) k Ω H)

end IsRadicalFamily

end TauCeti.FiniteTypeCommHopfAlgCat
