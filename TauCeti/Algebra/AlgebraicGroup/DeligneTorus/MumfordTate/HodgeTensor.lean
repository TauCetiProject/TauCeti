/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Fixed
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.TensorAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Kernel
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedTensorStabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.TensorAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer.ComoduleAlgebra
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# The Mumford–Tate group as the fixer of Hodge tensors

Let `G` be an affine group over `ℚ` with coordinate Hopf algebra `H`, and let `h : S → G_ℝ` be a
homomorphism from the Deligne torus. Through `h`, the real extension of a representation `M` of
`G` is a representation of `S` (`TauCeti.DeligneTorus.realComodule`), so `ℂ ⊗ M` splits into Hodge
components `M^{p,q}`. A **Hodge class** of `M` is a rational vector `m ∈ M` of type `(0, 0)`.

This file proves that a rational vector is a Hodge class exactly when the Mumford–Tate group
`MT(h)` fixes it: the stabilizer of `m` is a closed `ℚ`-subgroup of `G`, and `h` factors through
its real extension exactly when `S` fixes `1 ⊗ m`, that is, when `m` is of type `(0, 0)`.

For a finite-dimensional representation `V`, the mixed tensors of `V` are the elements of
`TensorAlgebra ℚ (V × Vᵛ)`, the direct sum of all tensor products whose factors are `V` or its
dual `Vᵛ`, in any order. No Tate twist occurs, so `G` acts on them. The Hodge classes among them
are the **Hodge tensors** of `V`. They form a subalgebra. When `G` and `MT(h)` are linearly
reductive and `V` is faithful, `MT(h)` is the common fixer of finitely many Hodge tensors, hence
also of all of them. This holds scheme-theoretically: as an equality of Hopf ideals, and on points
with values in every commutative `ℚ`-algebra.

No condition on the weight of `h` is imposed. When `G = GL(V)` and the weight cocharacter of `h` is
defined over `ℚ`, `h` is a rational Hodge structure on `V`, not necessarily pure, and these are its
Hodge tensors.

## Main definitions

* `TauCeti.DeligneTorus.hodgeClasses M h`: the subspace of Hodge classes of `M`.
* `TauCeti.DeligneTorus.hodgeTensors V h`: the subalgebra of Hodge tensors of `V`.

## Main results

* `TauCeti.DeligneTorus.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses`:
  **`MT(h)` fixes `m` exactly when `m` is of type `(0, 0)`**;
  `TauCeti.DeligneTorus.mem_hodgeClasses_iff_coact_mkQuotient` and
  `TauCeti.DeligneTorus.mem_hodgeClasses_iff_forall_endOfPoint` are the same statement for the
  coaction of the coordinate ring of `MT(h)` and for its points.
* `TauCeti.DeligneTorus.mem_hodgeClasses_tensorAlgebra_iff`: a rational tensor is a Hodge class
  exactly when it is of total type `(0, 0)` for the Hodge decomposition of its factors.
* `TauCeti.DeligneTorus.exists_hodgeTensors_iSup_stabilizerHopfIdeal_eq_mumfordTateHopfIdeal`:
  **`MT(h)` is the common stabilizer of finitely many Hodge tensors**.
* `TauCeti.DeligneTorus.iSup_stabilizerHopfIdeal_hodgeTensors_eq_mumfordTateHopfIdeal`: `MT(h)` is
  the common stabilizer of all Hodge tensors.
* `TauCeti.DeligneTorus.exists_hodgeTensors_mem_quotientPointsSubgroup_iff` and
  `TauCeti.DeligneTorus.mem_quotientPointsSubgroup_mumfordTateHopfIdeal_iff`: the same two
  statements on points.

## References

* P. Deligne, *Hodge cycles on abelian varieties* (notes by J. S. Milne), §3, Proposition 3.1(c),
  p. 22, and Proposition 3.4, p. 24.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-! ### Hodge classes -/

section HodgeClasses

variable {H : _root_.CommHopfAlgCat.{0} ℚ}

section Definition

variable (M : Type*) [AddCommGroup M] [Module ℚ M] [Comodule ℚ H M]

/-- **The Hodge classes of a representation.** For a representation `M` of an affine group `G` over
`ℚ` and a homomorphism `h : S → G_ℝ`, the rational subspace of the vectors `m ∈ M` whose image
`1 ⊗ (1 ⊗ m)` in `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] M)` is of Hodge type `(0, 0)` for the representation of `S`
defined by `h`. -/
def hodgeClasses (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) : Submodule ℚ M where
  carrier := {m | letI := realComodule M h
    (1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] m) ∈ hodgeComponent (ℝ ⊗[ℚ] M) 0 0}
  add_mem' hx hy := by
    simpa only [Set.mem_ofPred_eq, TensorProduct.tmul_add] using add_mem hx hy
  zero_mem' := by simp
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq, TensorProduct.tmul_smul, ← algebraMap_smul ℝ c, TensorProduct.tmul_smul]
    exact Submodule.smul_of_tower_mem _ _ hx

variable {M}

/-- A rational vector is a Hodge class exactly when it is of type `(0, 0)` in the representation of
`S` defined by `h`. -/
theorem mem_hodgeClasses_iff {h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S} {m : M} :
    letI := realComodule M h
    m ∈ hodgeClasses M h ↔ (1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] m) ∈ hodgeComponent (ℝ ⊗[ℚ] M) 0 0 :=
  Iff.rfl

end Definition

variable {M N : Type*} [AddCommGroup M] [Module ℚ M] [Comodule ℚ H M]
  [AddCommGroup N] [Module ℚ N] [Comodule ℚ H N]
  {h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S}

/-- A rational vector is a Hodge class exactly when `S`, acting through `h`, fixes it. -/
theorem mem_hodgeClasses_iff_coact_realComodule {m : M} :
    letI := realComodule M h
    m ∈ hodgeClasses M h ↔
      (realComodule M h).coact ((1 : ℝ) ⊗ₜ[ℚ] m) = ((1 : ℝ) ⊗ₜ[ℚ] m) ⊗ₜ[ℝ] (1 : S) := by
  let _ := realComodule M h
  rw [mem_hodgeClasses_iff, one_tmul_mem_hodgeComponent_zero_zero_iff]

/-- **The Mumford–Tate group fixes exactly the Hodge classes.** The stabilizer in `G` of a rational
vector `m` contains `MT(h)`, that is, its Hopf ideal lies below the Mumford–Tate ideal, exactly
when `m` is of type `(0, 0)`. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses {m : M} :
    Comodule.stabilizerHopfIdeal ℚ H m ≤ mumfordTateHopfIdeal h ↔ m ∈ hodgeClasses M h := by
  let _ := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
  let _ : Comodule ℝ S (ℝ ⊗[ℚ] M) := Comodule.Corestrict h.hom.toCoalgHom
  -- `S` is a `ℚ`-algebra through `ℝ`, to read points of `G_ℝ` with values in `S` as points of `G`
  let _ : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)
  have _ : IsScalarTower ℚ ℝ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [le_mumfordTateHopfIdeal_iff_toIdeal_le_rationalCoordinateKernel,
    mem_hodgeClasses_iff_coact_realComodule, realComodule_def,
    ← Comodule.stabilizerHopfIdeal_eq_bot_iff, Comodule.stabilizerHopfIdeal_corestrict_eq_bot_iff,
    Comodule.stabilizerHopfIdeal_baseChange_le_ker_iff]
  -- the two kernels consist of the `x` with `h*(1 ⊗ x) = 0`
  refine iff_of_eq (congrArg _ (Ideal.ext fun x ↦ ?_))
  simp

/-- The Mumford–Tate group fixes the Hodge classes, as a statement on the coaction: `m` is a Hodge
class exactly when it is a fixed vector of `M` restricted to `MT(h)`. -/
theorem mem_hodgeClasses_iff_coact_mkQuotient {m : M} :
    letI : Comodule ℚ (_root_.CommHopfAlgCat.quotient H (mumfordTateHopfIdeal h)) M :=
      Comodule.Corestrict
        (_root_.CommHopfAlgCat.mkQuotient H (mumfordTateHopfIdeal h)).hom.toCoalgHom
    m ∈ hodgeClasses M h ↔
      Comodule.coact (R := ℚ)
          (C := _root_.CommHopfAlgCat.quotient H (mumfordTateHopfIdeal h)) m = m ⊗ₜ[ℚ] 1 := by
  let _ : Comodule ℚ (_root_.CommHopfAlgCat.quotient H (mumfordTateHopfIdeal h)) M :=
    Comodule.Corestrict
      (_root_.CommHopfAlgCat.mkQuotient H (mumfordTateHopfIdeal h)).hom.toCoalgHom
  rw [← stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses,
    ← Comodule.stabilizerHopfIdeal_eq_bot_iff, Comodule.stabilizerHopfIdeal_corestrict_eq_bot_iff,
    ← HopfIdeal.toIdeal_le_toIdeal]
  refine iff_of_eq (congrArg _ (Ideal.ext fun x ↦ ?_))
  simp

/-- **On points**: a rational vector is a Hodge class exactly when every point of `MT(h)`, with
values in any commutative `ℚ`-algebra, fixes it. -/
theorem mem_hodgeClasses_iff_forall_endOfPoint {m : M} :
    m ∈ hodgeClasses M h ↔
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : WithConv (H →ₐ[ℚ] A)),
        g ∈ quotientPointsSubgroup H (mumfordTateHopfIdeal h) (CommAlgCat.of ℚ A) →
          Comodule.endOfPoint M g.ofConv (1 ⊗ₜ[ℚ] m) = 1 ⊗ₜ[ℚ] m := by
  rw [← stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses,
    HopfIdeal.le_iff_forall_quotientPointsSubgroup_le]
  exact ⟨fun hm A _ _ g hg ↦
      (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint m g).mp
        (hm (CommAlgCat.of ℚ A) hg),
    fun hm A g hg ↦
      (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint m g).mpr (hm A g hg)⟩

/-- A vector fixed by `G` is a Hodge class. -/
theorem mem_hodgeClasses_of_coact_eq_tmul_one {m : M}
    (hm : Comodule.coact (R := ℚ) (C := H) m = m ⊗ₜ[ℚ] (1 : H)) : m ∈ hodgeClasses M h := by
  rw [← stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses,
    (Comodule.stabilizerHopfIdeal_eq_bot_iff m).mpr hm]
  exact bot_le

/-- Morphisms of representations carry Hodge classes to Hodge classes. -/
theorem map_mem_hodgeClasses (f : Comodule.Hom ℚ H M N) {m : M} (hm : m ∈ hodgeClasses M h) :
    f m ∈ hodgeClasses N h := by
  rw [← stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses] at hm ⊢
  exact (Comodule.stabilizerHopfIdeal_map_le f m).trans hm

/-- An injective morphism of representations detects Hodge classes. -/
theorem map_mem_hodgeClasses_iff_of_injective (f : Comodule.Hom ℚ H M N)
    (hf : Function.Injective f) {m : M} : f m ∈ hodgeClasses N h ↔ m ∈ hodgeClasses M h := by
  rw [← stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses,
    ← stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses,
    Comodule.stabilizerHopfIdeal_map_of_injective f hf]

attribute [local instance] Comodule.Prod in
/-- A pair is a Hodge class of `M × N` exactly when both components are Hodge classes. -/
theorem mem_hodgeClasses_prod_iff {x : M × N} :
    x ∈ hodgeClasses (M × N) h ↔ x.1 ∈ hodgeClasses M h ∧ x.2 ∈ hodgeClasses N h := by
  refine ⟨fun hx ↦ ⟨by simpa using map_mem_hodgeClasses Comodule.prodFst hx,
    by simpa using map_mem_hodgeClasses Comodule.prodSnd hx⟩, fun hx ↦ ?_⟩
  simpa using add_mem (map_mem_hodgeClasses (N := M × N) Comodule.prodInl hx.1)
    (map_mem_hodgeClasses (N := M × N) Comodule.prodInr hx.2)

attribute [local instance] Comodule.tensorAlgebra in
/-- **The type of a rational tensor through its factors.** A rational tensor `t ∈ T(M)` is a Hodge
class exactly when its image in `T(ℂ ⊗ M)` lies in the piece of degree `(0, 0)` of the grading
induced by the Hodge decomposition of `ℂ ⊗ M`, that is, when it is a sum of products
`m₁ ⊗ ⋯ ⊗ mₖ` of vectors `mᵢ ∈ M^{pᵢ,qᵢ}` with `∑ pᵢ = 0` and `∑ qᵢ = 0`
(`TauCeti.tensorAlgebraPiece_eq_span`). -/
theorem mem_hodgeClasses_tensorAlgebra_iff {t : TensorAlgebra ℚ M} :
    letI := realComodule M h
    t ∈ hodgeClasses (TensorAlgebra ℚ M) h ↔
      TensorAlgebra.baseChange ℝ (ℝ ⊗[ℚ] M) ℂ (TensorAlgebra.baseChange ℚ M ℝ t) ∈
        tensorAlgebraPiece (hodgeGrading (ℝ ⊗[ℚ] M)) (0, 0) := by
  let _ : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)
  have _ : IsScalarTower ℚ ℝ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- the point of `G` with values in `O(S)` defined by `h`; `t` is a Hodge class when it fixes `t`
  let δ : H →ₐ[ℚ] S :=
    ((h.hom : ℝ ⊗[ℚ] H →ₐ[ℝ] S).restrictScalars ℚ).comp Algebra.TensorProduct.includeRight
  have hδ : (Comodule.stabilizerHopfIdeal ℚ H t).toIdeal ≤ rationalCoordinateKernel h ↔
      Comodule.endOfPoint (TensorAlgebra ℚ M) δ (1 ⊗ₜ[ℚ] t) = 1 ⊗ₜ[ℚ] t := by
    rw [← Comodule.stabilizerHopfIdeal_le_ker_iff t (WithConv.toConv δ)]
    refine iff_of_eq (congrArg _ (Ideal.ext fun x ↦ ?_))
    simp [δ]
  -- through `h`, the universal point of `S` acts on `ℝ ⊗ M` as the real extension of `δ`
  have hE : letI := realComodule M h
      Comodule.endOfPoint (ℝ ⊗[ℚ] M) (AlgHom.id ℝ S) =
      letI := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
      Comodule.endOfPoint (ℝ ⊗[ℚ] M) (AlgHom.liftEquiv ℚ ℝ H S δ) := by
    rw [show AlgHom.liftEquiv ℚ ℝ H S δ = (AlgHom.id ℝ S).comp (h.hom : ℝ ⊗[ℚ] H →ₐ[ℝ] S) from
      (AlgHom.liftEquiv ℚ ℝ H S).apply_symm_apply _,
      realComodule_def]
    let _ := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
    exact Comodule.endOfPoint_corestrict (V := ℝ ⊗[ℚ] M) h.hom (AlgHom.id ℝ S)
  let _ := realComodule M h
  rw [← stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses,
    le_mumfordTateHopfIdeal_iff_toIdeal_le_rationalCoordinateKernel, hδ,
    ← TensorAlgebra.baseChangeEquiv_one_tmul (S := ℂ),
    baseChangeEquiv_mem_tensorAlgebraPiece_iff, one_tmul_mem_hodgeComponent_zero_zero_iff,
    ← Comodule.stabilizerHopfIdeal_eq_bot_iff,
    ← HopfIdeal.toIdeal_le_ker_iff_of_injective (f := AlgHom.id ℝ S)
      (AlgHom.coe_id ℝ S ▸ Function.injective_id)]
  refine Iff.trans ?_ (Comodule.stabilizerHopfIdeal_le_ker_iff _
    (WithConv.toConv (AlgHom.id ℝ S))).symm
  rw [WithConv.ofConv_toConv, ← Comodule.endOfPoint_tensorAlgebra_baseChange_eq_iff (K := ℝ) δ t,
    Comodule.endOfPoint_tensorAlgebra_one_tmul_eq_iff (AlgHom.id ℝ S), hE]
  let _ := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
  exact Comodule.endOfPoint_tensorAlgebra_one_tmul_eq_iff _ _

end HodgeClasses

/-! ### Hodge tensors -/

section HodgeTensors

variable {H : _root_.CommHopfAlgCat.{0} ℚ}

attribute [local instance] Comodule.dual Comodule.Prod Comodule.tensorAlgebra

/-- **The Hodge tensors of a representation.** For a finite-dimensional representation `V` of an
affine group `G` over `ℚ` and a homomorphism `h : S → G_ℝ`, the subalgebra of the mixed tensors
`TensorAlgebra ℚ (V × Vᵛ)` formed by the rational tensors of type `(0, 0)`
(`TauCeti.DeligneTorus.hodgeClasses`). -/
noncomputable def hodgeTensors (V : Type*) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [Comodule ℚ H V] (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    Subalgebra ℚ (TensorAlgebra ℚ (V × Module.Dual ℚ V)) where
  __ := hodgeClasses (TensorAlgebra ℚ (V × Module.Dual ℚ V)) h
  mul_mem' {x y} hx hy := by
    have hx' := stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses.mpr hx
    have hy' := stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses.mpr hy
    exact stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses.mp
      (((Comodule.isRightComoduleAlgebra_tensorAlgebra ℚ H _).stabilizerHopfIdeal_mul_le x y).trans
        (sup_le hx' hy'))
  algebraMap_mem' c := by
    refine stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses.mp ?_
    rw [(Comodule.isRightComoduleAlgebra_tensorAlgebra ℚ H _).stabilizerHopfIdeal_algebraMap]
    exact bot_le

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Comodule ℚ H V]
  {h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S}

/-- A Hodge tensor is a Hodge class of the representation of `G` on mixed tensors. -/
@[simp]
theorem mem_hodgeTensors_iff {t : TensorAlgebra ℚ (V × Module.Dual ℚ V)} :
    t ∈ hodgeTensors V h ↔ t ∈ hodgeClasses (TensorAlgebra ℚ (V × Module.Dual ℚ V)) h :=
  Iff.rfl

/-- **The Mumford–Tate group fixes exactly the Hodge tensors**: a rational mixed tensor is of type
`(0, 0)` exactly when its stabilizer in `G` contains `MT(h)`. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeTensors
    {t : TensorAlgebra ℚ (V × Module.Dual ℚ V)} :
    Comodule.stabilizerHopfIdeal ℚ H t ≤ mumfordTateHopfIdeal h ↔ t ∈ hodgeTensors V h :=
  stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeClasses

/-- The tensor of degree one given by a vector `v` and a functional `φ` is a Hodge tensor exactly
when `v` and `φ` are Hodge classes. -/
theorem ι_mem_hodgeTensors_iff {x : V × Module.Dual ℚ V} :
    TensorAlgebra.ι ℚ x ∈ hodgeTensors V h ↔
      x.1 ∈ hodgeClasses V h ∧ x.2 ∈ hodgeClasses (Module.Dual ℚ V) h := by
  rw [mem_hodgeTensors_iff, ← Comodule.Hom.tensorAlgebraι_apply (H := H),
    map_mem_hodgeClasses_iff_of_injective _ (fun _ _ ↦ by simp),
    mem_hodgeClasses_prod_iff]

end Basic

variable {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Comodule ℚ H V]
  (hV : Comodule.IsFaithful (k := ℚ) (H := H) (V := V))
  (hG : Coalgebra.IsLinearlyReductive.{0, 0, 0} ℚ H)
  (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S)
  (hMT : Coalgebra.IsLinearlyReductive.{0, 0, 0} ℚ (H ⧸ (mumfordTateHopfIdeal h).toIdeal))

include hV hG hMT

/-- **The Mumford–Tate group is the fixer of finitely many Hodge tensors.** Let `V` be a faithful
representation of a linearly reductive affine group `G` over `ℚ`, and let `h : S → G_ℝ` have
linearly reductive Mumford–Tate group. There are finitely many Hodge tensors of `V` whose common
stabilizer in `G`, as a closed subgroup scheme, is `MT(h)`. -/
theorem exists_hodgeTensors_iSup_stabilizerHopfIdeal_eq_mumfordTateHopfIdeal :
    ∃ (n : ℕ) (t : Fin n → hodgeTensors V h),
      ⨆ i, Comodule.stabilizerHopfIdeal ℚ H (t i : TensorAlgebra ℚ (V × Module.Dual ℚ V)) =
        mumfordTateHopfIdeal h := by
  obtain ⟨n, t, ht⟩ := (mumfordTateHopfIdeal h).exists_mixedTensor_iSup_stabilizerHopfIdeal_eq
    hV hG hMT
  refine ⟨n, fun i ↦ ⟨t i, stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeTensors.mp ?_⟩,
    ht⟩
  rw [← ht, ← HopfIdeal.toIdeal_le_toIdeal, HopfIdeal.iSup_toIdeal]
  exact le_iSup (fun i ↦ (Comodule.stabilizerHopfIdeal ℚ H (t i)).toIdeal) i

/-- **The Mumford–Tate group is the fixer of all Hodge tensors**, as a closed subgroup scheme of
`G`, when `V` is faithful and `G` and `MT(h)` are linearly reductive. -/
theorem iSup_stabilizerHopfIdeal_hodgeTensors_eq_mumfordTateHopfIdeal :
    ⨆ t : hodgeTensors V h,
      Comodule.stabilizerHopfIdeal ℚ H (t : TensorAlgebra ℚ (V × Module.Dual ℚ V)) =
        mumfordTateHopfIdeal h := by
  obtain ⟨n, t, ht⟩ :=
    exists_hodgeTensors_iSup_stabilizerHopfIdeal_eq_mumfordTateHopfIdeal hV hG h hMT
  refine le_antisymm ?_ (ht ▸ ?_) <;>
    rw [← HopfIdeal.toIdeal_le_toIdeal, HopfIdeal.iSup_toIdeal]
  · exact iSup_le fun t ↦ HopfIdeal.toIdeal_le_toIdeal.mpr <|
      stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeTensors.mpr t.property
  · rw [HopfIdeal.iSup_toIdeal]
    exact iSup_le fun i ↦ le_iSup (fun t : hodgeTensors V h ↦ (Comodule.stabilizerHopfIdeal ℚ H
      (t : TensorAlgebra ℚ (V × Module.Dual ℚ V))).toIdeal) (t i)

/-- **The Mumford–Tate group as a pointwise fixer of finitely many Hodge tensors.** When `V` is
faithful and `G` and `MT(h)` are linearly reductive, there are finitely many Hodge tensors of `V`
such that, over every commutative `ℚ`-algebra `A`, a point of `G(A)` lies in `MT(h)(A)` exactly
when it fixes each of them. -/
theorem exists_hodgeTensors_mem_quotientPointsSubgroup_iff :
    ∃ (n : ℕ) (t : Fin n → hodgeTensors V h),
      ∀ (A : Type*) [CommRing A] [Algebra ℚ A] (g : WithConv (H →ₐ[ℚ] A)),
        g ∈ quotientPointsSubgroup H (mumfordTateHopfIdeal h) (CommAlgCat.of ℚ A) ↔
          ∀ i, Comodule.endOfPoint (TensorAlgebra ℚ (V × Module.Dual ℚ V)) g.ofConv
            (1 ⊗ₜ[ℚ] (t i : TensorAlgebra ℚ (V × Module.Dual ℚ V))) = 1 ⊗ₜ[ℚ] ↑(t i) := by
  obtain ⟨n, t, ht⟩ :=
    exists_hodgeTensors_iSup_stabilizerHopfIdeal_eq_mumfordTateHopfIdeal hV hG h hMT
  refine ⟨n, t, fun A _ _ g ↦ ?_⟩
  rw [← ht, _root_.CommHopfAlgCat.quotientPointsSubgroup_iSup, Subgroup.mem_iInf]
  exact forall_congr' fun i ↦
    Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint _ g

/-- **The Mumford–Tate group as the pointwise fixer of all Hodge tensors.** When `V` is faithful and
`G` and `MT(h)` are linearly reductive, a point of `G` with values in a commutative `ℚ`-algebra
lies in `MT(h)` exactly when it fixes every Hodge tensor of `V`. -/
theorem mem_quotientPointsSubgroup_mumfordTateHopfIdeal_iff {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : WithConv (H →ₐ[ℚ] A)) :
    g ∈ quotientPointsSubgroup H (mumfordTateHopfIdeal h) (CommAlgCat.of ℚ A) ↔
      ∀ t ∈ hodgeTensors V h, Comodule.endOfPoint (TensorAlgebra ℚ (V × Module.Dual ℚ V)) g.ofConv
        (1 ⊗ₜ[ℚ] t) = 1 ⊗ₜ[ℚ] t := by
  rw [← iSup_stabilizerHopfIdeal_hodgeTensors_eq_mumfordTateHopfIdeal hV hG h hMT,
    _root_.CommHopfAlgCat.quotientPointsSubgroup_iSup, Subgroup.mem_iInf, Subtype.forall]
  exact forall₂_congr fun t _ ↦
    Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint t g

end HodgeTensors

end TauCeti.DeligneTorus
