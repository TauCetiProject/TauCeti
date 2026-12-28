/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Kernel
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Morphism
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Decent

/-!
# Unramified Galois cohomology is the Newton kernel

Let `E` be a nonarchimedean local field of any characteristic, `E^{ur}` its maximal unramified
extension, `Breve E` the completion of `E^{ur}`, and `σ` the arithmetic Frobenius. Let `G` be a
smooth affine group over `E`, for instance a reductive group or a torus, which may be ramified. The
injective map

`H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)`

of `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet` sends the class of a cocycle to the
class of its value at `σ`. This file shows that its image is the *Newton kernel* of `G`, the set of
classes with trivial Newton morphism (`TauCeti.MaxUnramifiedCompletion.KottwitzSet.newtonKernel`).

The image consists of the classes of the `b` with `b σ(b) ⋯ σ^(r-1)(b) = 1` for some `r > 0`. This
equation says that `b` is decent of period `r` with the trivial cocharacter. The cocharacter of a
decent point is `r ν_b`, so `ν_b` is trivial, and this direction needs no smoothness. Conversely,
if `G` is smooth, then every class has a decent representative `b`. If its Newton morphism is
trivial, then so is its cocharacter `l`, and `b σ(b) ⋯ σ^(r-1)(b) = l(π) = 1`.

If `G` is commutative, then `B(G)` is a group, and the Newton kernel is its torsion subgroup. If the
center of `G` is finite, for instance if `G` is semisimple, or if `G` has no nontrivial central
cocharacter over `E`, then the Newton kernel is the set of basic classes.

## Main definitions

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `nonabelianH1EquivNewtonKernel`: the bijection of `H¹(Gal(E^{ur}/E), G(E^{ur}))` with the Newton
  kernel.
* `nonabelianH1MulEquivTorsion`: for commutative `G`, the isomorphism of
  `H¹(Gal(E^{ur}/E), G(E^{ur}))` with the torsion subgroup of `B(G)`.

## Main results

* `nonabelianH1ToKottwitzSet_mem_newtonKernel`: the classes from Galois cohomology have trivial
  Newton morphism.
* `range_nonabelianH1ToKottwitzSet`: the image of Galois cohomology is the Newton kernel.
* `range_nonabelianH1ToKottwitzSet_eq_setOf_isBasic`: if the center of `G` is finite, the image is
  the set of basic classes. By
  `range_nonabelianH1ToKottwitzSet_eq_setOf_isBasic_of_forall_cocharacter` this also holds if every
  central cocharacter of `G` over `E` is trivial.
* `KottwitzSet.mem_newtonKernel_iff_isOfFinOrder`: for commutative `G`, the Newton kernel consists
  of the classes of finite order.
* `KottwitzSet.newtonKernel_generalLinear`: for `G = GL_n` the Newton kernel is the class of `1`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§1–5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §1.3.3, p. 3: the
  classes with trivial Newton morphism are the image of `H¹`. This is the source of
  `range_nonabelianH1ToKottwitzSet`.
* M. Rapoport, M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), Theorem 1.15.
-/

public section

open ValuativeRel WithConv

namespace TauCeti.MaxUnramifiedCompletion

open KottwitzSet

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

-- Fire before `nonabelianH1ToKottwitzSet_mk`, which would leave a goal about a Newton morphism.
/-- **Classes from Galois cohomology have trivial Newton morphism.** The group need not be smooth or
of finite type. -/
@[simp↓]
theorem nonabelianH1ToKottwitzSet_mem_newtonKernel {H : Type*} [Semiring H] [HopfAlgebra E H]
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    nonabelianH1ToKottwitzSet E H x ∈ newtonKernel E H := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨r, hr, b, hb, h⟩ := exists_twistedNorm_eq_one_and_mk_eq_nonabelianH1ToKottwitzSet x
  -- The norm of `b` is `1`, so `b` is decent with the trivial cocharacter.
  have hdec := (isDecentPoint_trivialCocharacter_iff (σ := frobenius E)
    (π := .mk0 _ hπ.algebraMap_breve_ne_zero)).2 ⟨Nat.pos_of_ne_zero hr, hb⟩
  rw [← h, mk_mem_newtonKernel_iff]
  exact (hdec.eq_trivialCocharacter_iff_maxUnramifiedCompletion_newtonHom_eq hπ rfl).1 rfl

section Smooth

variable (E) (H : Type*) [CommRing H] [HopfAlgebra E H] [Algebra.Smooth E H]

/-- **Unramified Galois cohomology is the Newton kernel.** For a smooth affine group `G` over a
nonarchimedean local field `E`, the image of `H¹(Gal(E^{ur}/E), G(E^{ur}))` in Kottwitz's set `B(G)`
is the set of classes with trivial Newton morphism. See Kottwitz, *B(G) for all local and global
fields*, §1.3.3. -/
theorem range_nonabelianH1ToKottwitzSet :
    Set.range (nonabelianH1ToKottwitzSet E H) = newtonKernel E H := by
  have : Algebra.FiniteType E H := inferInstance
  have : ContinuousSMul Gal(Unramified E/E) (GaloisPoints E H (Unramified E)) := inferInstance
  refine (Set.range_subset_iff.2 (nonabelianH1ToKottwitzSet_mem_newtonKernel (H := H))).antisymm
    fun x hx ↦ ?_
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : (Breve E)ˣ, (ϖ : Breve E) = algebraMap E (Breve E) π :=
    ⟨.mk0 _ hπ.algebraMap_breve_ne_zero, rfl⟩
  -- The cocharacter of a decent representative is trivial, so its norm is `1`.
  obtain ⟨b, r, rfl, hr, h⟩ := exists_mk_eq_and_isDecentPoint hπ hϖ x
  obtain ⟨l, hl⟩ := h r hr dvd_rfl
  obtain rfl := (hl.eq_trivialCocharacter_iff_maxUnramifiedCompletion_newtonHom_eq hπ hϖ).2
    (mk_mem_newtonKernel_iff.1 hx)
  exact (mem_range_nonabelianH1ToKottwitzSet_iff (E := E) (H := H)).2
    ⟨r, hr.ne', b, (isDecentPoint_trivialCocharacter_iff.1 hl).2, rfl⟩

/-- **The bijection of `H¹(Gal(E^{ur}/E), G(E^{ur}))` with the Newton kernel** of a smooth affine
group `G`. It sends the class of a cocycle to the class of its value at the Frobenius. -/
noncomputable def nonabelianH1EquivNewtonKernel :
    NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E)) ≃ newtonKernel E H :=
  (Equiv.ofInjective _ (nonabelianH1ToKottwitzSet_injective E H)).trans
    (Set.equivOfEq (range_nonabelianH1ToKottwitzSet E H))

variable {E H}

@[simp]
theorem coe_nonabelianH1EquivNewtonKernel_apply
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    (nonabelianH1EquivNewtonKernel E H x : KottwitzSet E H) = nonabelianH1ToKottwitzSet E H x :=
  (rfl)

@[simp]
theorem nonabelianH1ToKottwitzSet_nonabelianH1EquivNewtonKernel_symm (x : newtonKernel E H) :
    nonabelianH1ToKottwitzSet E H ((nonabelianH1EquivNewtonKernel E H).symm x) = x := by
  rw [← coe_nonabelianH1EquivNewtonKernel_apply, Equiv.apply_symm_apply]

/-- **If every central cocharacter of the smooth group `G` over `E` is trivial**, for instance if
`G` is an anisotropic torus, then the image of `H¹(Gal(E^{ur}/E), G(E^{ur}))` in `B(G)` is the set
of basic classes. -/
theorem range_nonabelianH1ToKottwitzSet_eq_setOf_isBasic_of_forall_cocharacter
    (h : ∀ l : H →ₐc[E] LaurentPolynomial E,
      HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) → l = trivialCocharacter E H) :
    Set.range (nonabelianH1ToKottwitzSet E H) = {x | x.IsBasic} := by
  rw [range_nonabelianH1ToKottwitzSet]
  exact Set.ext fun _ ↦ (isBasic_iff_mem_newtonKernel_of_forall_cocharacter h).symm

/-- **If the center of the smooth group `G` is finite**, for instance if `G` is semisimple, then the
image of `H¹(Gal(E^{ur}/E), G(E^{ur}))` in `B(G)` is the set of basic classes. -/
theorem range_nonabelianH1ToKottwitzSet_eq_setOf_isBasic
    [Module.Finite E (CommHopfAlgCat.centerCoordinateHopfAlgebra (.of E H))] :
    Set.range (nonabelianH1ToKottwitzSet E H) = {x | x.IsBasic} := by
  rw [range_nonabelianH1ToKottwitzSet]
  exact Set.ext fun _ ↦ isBasic_iff_mem_newtonKernel.symm

section Commutative

variable [Coalgebra.IsCocomm E H]

/-- **For a smooth commutative group, for instance a torus, the Newton kernel consists of the
classes of finite order.** -/
theorem KottwitzSet.mem_newtonKernel_iff_isOfFinOrder {x : KottwitzSet E H} :
    x ∈ newtonKernel E H ↔ IsOfFinOrder x := by
  refine ⟨fun hx ↦ ?_, IsOfFinOrder.mem_newtonKernel⟩
  rw [← range_nonabelianH1ToKottwitzSet] at hx
  obtain ⟨y, rfl⟩ := hx
  exact nonabelianH1ToKottwitzSetHom_apply (E := E) y ▸ isOfFinOrder_nonabelianH1ToKottwitzSetHom y

variable (E H)

/-- For a smooth commutative group `G`, the image of `H¹(Gal(E^{ur}/E), G(E^{ur}))` is the torsion
subgroup of `B(G)`. -/
theorem range_nonabelianH1ToKottwitzSetHom :
    (nonabelianH1ToKottwitzSetHom E H).range = CommGroup.torsion (KottwitzSet E H) := by
  ext x
  rw [CommGroup.mem_torsion, ← mem_newtonKernel_iff_isOfFinOrder,
    ← range_nonabelianH1ToKottwitzSet]
  simp only [MonoidHom.mem_range, nonabelianH1ToKottwitzSetHom_apply, Set.mem_range]

/-- **Unramified Galois cohomology is the torsion of `B(G)`** for a smooth commutative group `G`,
for instance a torus. The isomorphism sends the class of a cocycle to the class of its value at the
Frobenius. -/
noncomputable def nonabelianH1MulEquivTorsion :
    NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E)) ≃*
      CommGroup.torsion (KottwitzSet E H) :=
  (MonoidHom.ofInjective (f := nonabelianH1ToKottwitzSetHom E H) fun x y h ↦
    nonabelianH1ToKottwitzSet_injective E H (by simpa using h)).trans
      (MulEquiv.subgroupCongr (range_nonabelianH1ToKottwitzSetHom E H))

variable {E H}

@[simp]
theorem coe_nonabelianH1MulEquivTorsion_apply
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    (nonabelianH1MulEquivTorsion E H x : KottwitzSet E H) = nonabelianH1ToKottwitzSet E H x :=
  nonabelianH1ToKottwitzSetHom_apply x

@[simp]
theorem nonabelianH1ToKottwitzSet_nonabelianH1MulEquivTorsion_symm
    (x : CommGroup.torsion (KottwitzSet E H)) :
    nonabelianH1ToKottwitzSet E H ((nonabelianH1MulEquivTorsion E H).symm x) = x := by
  rw [← coe_nonabelianH1MulEquivTorsion_apply, MulEquiv.apply_symm_apply]

end Commutative

end Smooth

/-- **The Newton kernel of `GL_n` is the class of `1`.** -/
@[simp]
theorem KottwitzSet.newtonKernel_generalLinear (n : ℕ) :
    newtonKernel E (GeneralLinear.coordinateHopfAlgebra E n) = {.mk _ 1} := by
  rw [← range_nonabelianH1ToKottwitzSet, range_nonabelianH1ToKottwitzSet_generalLinear]

end TauCeti.MaxUnramifiedCompletion
