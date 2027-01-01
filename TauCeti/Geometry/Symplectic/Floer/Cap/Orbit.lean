/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Grading
public import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
public import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow
public import TauCeti.Topology.Homotopy.AddCircle
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity

/-!
# Capped one-periodic orbits on a closed manifold

The generators of the capped Hamiltonian Floer complex of a closed manifold `M` are the
contractible one-periodic orbits `x` of a time-dependent vector field `X`, for instance the
Hamiltonian vector field `X_H`, each equipped with a cap class: a disc bounding `x`, up to gluing
spheres of zero area and zero first Chern number. This file assembles these generators from the
periodic solutions of `X` (`TauCeti.contractiblePeriodicSolutions`) and the cap classes of based
loops (`TauCeti.Floer.SphericalCapClass`), and equips them with the capped action, in the form
taken by the completed modules `TauCeti.NovikovModule` and the product of class-indexed counts of
`TauCeti.Geometry.Symplectic.Floer.Cap.Product`.

* **The loop of an orbit.** A contractible `1`-periodic solution `x` traces the loop
  `TauCeti.orbitLoop x : t ↦ x t`, `t ∈ [0, 1]`, based at `x 0`. It is null-homotopic
  relative to its base point (`TauCeti.orbitLoop_homotopic_refl`), so it has raw caps, and
  when `X` is `C^∞` it has a smooth based cap
  (`TauCeti.Floer.exists_isSmoothBasedCap_orbitLoop`): the orbit is `C^∞`
  (`TauCeti.contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent`) and every raw cap of a
  loop with a smooth periodic extension has a smooth representative
  (`TauCeti.Floer.exists_isSmoothBasedCap_iff`). A `1`-periodic solution of a `C^∞` field is
  contractible exactly when it bounds a disc in the sense of `TauCeti.IsCap`
  (`TauCeti.mem_contractiblePeriodicSolutions_iff_exists_isCap`).
* **Cap classes with the orientation of discs.** The raw caps of a loop are oriented from the loop
  to their centre, and the torsor `TauCeti.Floer.SphericalCapClass ω c γ` glues a class `B` at the
  centre with that orientation, which lowers the capped action by the area of `B`
  (`TauCeti.Floer.SphericalCapClass.action_vadd`). Capped Floer theory glues `B` to the disc
  oriented from its centre to the loop, which raises the action by the area of `B` and the grading
  by `2 c₁(B)`; this is the convention of the product of class-indexed counts, whose Floer Novikov
  ring is `TauCeti.Floer.NovikovRing`. The cap classes of the orbit `x` with this orientation are
  `TauCeti.Floer.OrbitCapClass ω c x`: the same classes, with `B +ᵥ q` the recapping `(-B) +ᵥ q`
  of `SphericalCapClass` (`TauCeti.Floer.OrbitCapClass.toSphericalCapClass_vadd`). They form a
  torsor under the spherical period group `Γ`.
* **Capped orbits and their action.** The capped orbits are
  `TauCeti.Floer.CappedOrbit ω c X = Σ x, OrbitCapClass ω c x`. For a closed `C¹` two-form `σ`
  whose integral over spheres is `ω` of their Hurewicz classes, and a Hamiltonian `Ham`, the
  capped action `TauCeti.Floer.CappedOrbit.action` is the capped action of the cap class
  (`TauCeti.Floer.SphericalCapClass.action`). On the cap class of a smooth based cap `u` it is the
  capped action `∫ D^* σ + ∫₀¹ Ham(t, x(t)) dt` of the disc `D` swept by `u` from its centre to `x`
  (`TauCeti.Floer.CappedOrbit.action_mk_homotopyClass`), and it obeys the recapping law
  `A(B +ᵥ q) = A(q) + ω(B)` (`TauCeti.Floer.CappedOrbit.action_vadd`). This is the equivariance
  `F ⟨x, B +ᵥ q⟩ = F ⟨x, q⟩ - (-area) B` of a potential for the periods `-area` under which the
  completed combinations of capped orbits, `NovikovModule R (CappedOrbit.action …)`, are a module
  over the Floer Novikov ring, free on any choice of reference caps when there are finitely many
  contractible orbits (`TauCeti.NovikovModule.basis`), as for a Hamiltonian whose contractible
  orbits are nondegenerate (`finite_contractiblePeriodicSolutions_hamiltonianVectorField` in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).
* **The Conley–Zehnder index of a capped orbit.** When `X` is the field of Hamiltonian vector
  fields of `Ham` for a symplectic form `σ`, the linearized flow along the loop of an orbit
  (`TauCeti.orbitLinearizedFlow`) is a continuous family of linear maps preserving `σ`
  (`TauCeti.continuous_orbitLinearizedFlow`, `TauCeti.SmoothTwoForm.eval₂_orbitLinearizedFlow`).
  When `c` is the first Chern number of `σ` on spherical classes, its Conley–Zehnder index along
  the discs of a cap class (`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex`) is the
  Conley–Zehnder index `TauCeti.Floer.CappedOrbit.conleyZehnderIndex` of the capped orbit. Gluing
  `B` to the disc raises it by the degree `2 c₁(B)`
  (`TauCeti.Floer.CappedOrbit.conleyZehnderIndex_vadd`), as it raises the action by the area of
  `B`. A capped orbit is determined by its orbit, its action and its index
  (`TauCeti.Floer.CappedOrbit.eq_iff_action_eq_and_conleyZehnderIndex_eq`).
* **The grading of a capped orbit.** The integer grading `TauCeti.Floer.CappedOrbit.grading` is the
  nearest integer to the index. At a nondegenerate orbit it is the index itself
  (`TauCeti.Floer.CappedOrbit.grading_eq_conleyZehnderIndex`), its parity `(-1) ^ (n + μ)` is the
  sign of `det (1 - dφ_1)` (`TauCeti.Floer.CappedOrbit.negOnePow_add_grading`), and gluing `B`
  raises it by `2 c₁(B)` for every orbit (`TauCeti.Floer.CappedOrbit.grading_vadd`). Its
  normalization at the constant orbits of a small Morse function is in
  `TauCeti.Geometry.Symplectic.Floer.Cap.ConstantOrbit`.
* **The sign of the index.** The index is Tau Ceti's coordinate-free Conley–Zehnder index
  (`TauCeti.SymplecticForm.conleyZehnderIndex`), which reads paths in bases in which the
  symplectic form has the matrix `J`. In the complex coordinates of `ℂⁿ`, where the grading of
  capped orbits is written `μ = -CZ`, the index has the opposite sign
  (`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`). So with the index
  of this file the grading `μ` is `+CZ`. It has the normalization of the grading: it is
  `ind_p(F) - n` on the one-periodic orbits of a small multiple of a Morse function `F`
  (`exists_pos_forall_conleyZehnderIndex_eq_manifoldMorseIndex_sub` in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`). It also has its recapping law: gluing `B` raises it
  by `2 c₁(B)` and the action by the area of `B`
  (`TauCeti.Floer.CappedOrbit.conleyZehnderIndex_vadd`, `TauCeti.Floer.CappedOrbit.action_vadd`).
* **The capped orbits of a Hamiltonian.** For the Hamiltonian vector fields of a smooth
  time-dependent Hamiltonian of a symplectic form, the capped action and the grading are
  `TauCeti.Floer.CappedOrbit.hamiltonianAction` and `TauCeti.Floer.CappedOrbit.hamiltonianGrading`.
* **Reflected capped orbits.** For the reflected field `X' t = -X (1 - t)`, the field of the
  reflected Hamiltonian `H∨ t = -H (1 - t)`, a capped orbit `⟨x, q⟩` of `X` reflects to the capped
  orbit `TauCeti.Floer.CappedOrbit.reflect` of `X'`: the orbit run backwards, `t ↦ x (1 - t)`
  (`TauCeti.reflectOrbit`), with the reflected cap class. Its loop is the reversed loop of `x`,
  based at the same point only up to the periodicity `x 1 = x 0`, so the reflected cap class
  (`TauCeti.Floer.SphericalCapClass.reflect`) is carried to it by
  `TauCeti.Floer.SphericalCapClass.congrLoop`. Reflection negates the capped action,
  `A_{H∨}(reflected x) = -A_H(x)` (`TauCeti.Floer.CappedOrbit.action_reflect`), and, when the
  suspension of `X` is complete, as on a compact manifold, the Conley–Zehnder index,
  `CZ(H∨, reflected cap) = -CZ(H, cap)` (`TauCeti.Floer.CappedOrbit.conleyZehnderIndex_reflect`),
  hence the grading at a nondegenerate orbit (`TauCeti.Floer.CappedOrbit.grading_reflect`). The
  linearized flow along the reflected orbit is `Φ'(t) = Φ(1 - t) ∘ Φ(1)⁻¹`
  (`TauCeti.orbitLinearizedFlow_reflectOrbit_apply`). These are the identities of the reflection
  dictionary between the capped conventions for `H` and for `H∨`, stated on the generators of the
  capped Floer complex.

## Main definitions

* `TauCeti.Floer.OrbitCapClass`: the cap classes of the orbit, with the orientation of discs.
* `TauCeti.Floer.OrbitCapClass.congrOrbit`: the identification of the cap classes of two orbits,
  possibly of different fields, which are the same curve.
* `TauCeti.Floer.CappedOrbit`: the capped contractible orbits.
* `TauCeti.Floer.CappedOrbit.action`: the capped action of a capped orbit.
* `TauCeti.Floer.CappedOrbit.conleyZehnderIndex`: the Conley–Zehnder index of a capped orbit.
* `TauCeti.Floer.CappedOrbit.grading`: the integer grading of a capped orbit.
* `TauCeti.Floer.CappedOrbit.hamiltonianAction`, `TauCeti.Floer.CappedOrbit.hamiltonianGrading`: the
  action and the grading of the capped orbits of a smooth Hamiltonian.
* `TauCeti.Floer.CappedOrbit.reflect`: the reflected capped orbit, for the reflected field.

## Main results

* `TauCeti.mem_contractiblePeriodicSolutions_iff_exists_isCap`: a one-periodic orbit of a `C^∞`
  field is contractible exactly when it bounds a disc.
* `TauCeti.Floer.exists_isSmoothBasedCap_orbitLoop`: the loop of an orbit of a `C^∞` field has a
  smooth based cap.
* `TauCeti.Floer.CappedOrbit.action_vadd`: the recapping law of the capped action.
* `TauCeti.Floer.CappedOrbit.hamiltonianAction_vadd_eq_sub`: the recapping law of the action of a
  Hamiltonian, in the form taken by the completed Floer chains.
* `TauCeti.Floer.CappedOrbit.action_mk_homotopyClass`: the action of the class of a smooth cap is
  the capped action of its disc.
* `TauCeti.Floer.CappedOrbit.conleyZehnderIndex_vadd`: the recapping law of the Conley–Zehnder
  index.
* `TauCeti.Floer.CappedOrbit.conleyZehnderIndex_mk_homotopyClass`: the index of the class of a
  smooth cap is the index of the linearized flow along the capped loop.
* `TauCeti.Floer.CappedOrbit.grading_eq_conleyZehnderIndex`,
  `TauCeti.Floer.CappedOrbit.grading_vadd`: the grading is the index at a nondegenerate orbit, and
  its recapping law.
* `TauCeti.Floer.CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading`: the recapping law of the
  grading of a Hamiltonian, for two cap classes of an orbit.
* `TauCeti.Floer.CappedOrbit.even_hamiltonianGrading_sub`: the parity of the grading does not depend
  on the cap.
* `TauCeti.Floer.CappedOrbit.action_reflect`,
  `TauCeti.Floer.CappedOrbit.conleyZehnderIndex_reflect`,
  `TauCeti.Floer.CappedOrbit.grading_reflect`: reflection negates the action, the Conley–Zehnder
  index and, at a nondegenerate orbit, the grading.
* `TauCeti.Floer.CappedOrbit.reflect_vadd`: reflection turns recapping by `B` into recapping by
  `-B`.
* `TauCeti.Floer.CappedOrbit.reflect_reflect`: reflection is an involution, so a bijection between
  the capped orbits of `X` and of the reflected field.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, Section 3 (the capped orbits generating the Floer
  complex over the Novikov ring).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 12.1 (Floer homology of a closed symplectic manifold).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a capped periodic orbit and
  its change under recapping).
-/

public section

noncomputable section

open Function Set AlgebraicTopology HomotopyGroup
-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x}

/-! ### The loop of a contractible orbit -/

instance (x : contractiblePeriodicSolutions X 1) : Nonempty (RawCap (orbitLoop x)) :=
  RawCap.nonempty_iff.2 (orbitLoop_homotopic_refl x)

/-- **Orbits of a smooth field have smooth caps.** If the time-dependent field `X` is `C^∞`, the
loop of every contractible `1`-periodic solution has a smooth based cap. -/
theorem exists_isSmoothBasedCap_orbitLoop [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (x : contractiblePeriodicSolutions X 1) : ∃ u, IsSmoothBasedCap I (orbitLoop x) u :=
  exists_isSmoothBasedCap_iff.2 ⟨orbitLoop_homotopic_refl x, x.val,
    contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX
      (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1,
    periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property),
        fun t ↦ by simp⟩

/-- **Contractible orbits bound discs.** A one-periodic orbit of a smooth time-dependent vector
field is contractible exactly when it has a cap. -/
theorem _root_.TauCeti.mem_contractiblePeriodicSolutions_iff_exists_isCap {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {X : ℝ → (x : M) → TangentSpace I x}
    [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [BoundarylessManifold I M]
    [T2Space M] (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {x : ℝ → M} (hx : x ∈ periodicSolutions X 1) :
    x ∈ contractiblePeriodicSolutions X 1 ↔ ∃ w, IsCap I w x := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hxp := periodic_of_mem_periodicSolutions hx
  have hxc := continuous_of_mem_periodicSolutions hx
  rw [mem_contractiblePeriodicSolutions, and_iff_right hx,
    hxp.exists_nullhomotopic_iff_loop_homotopic_refl hxc 0]
  have hxs := contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX
    (mem_periodicSolutions.1 hx).1
  exact (exists_isCap_iff_homotopic_refl hxs hxp fun t ↦ by simp).symm

/-! ### Cap classes with the orientation of discs -/

variable (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)

/-- The **cap classes of a contractible orbit** `x`, with the orientation of discs: the cap
classes `TauCeti.Floer.SphericalCapClass ω c (orbitLoop x)`, on which a class `B` of the period
group acts by gluing it to the disc oriented from its centre to the orbit, the recapping `(-B) +ᵥ q`
of `SphericalCapClass` (`TauCeti.Floer.OrbitCapClass.toSphericalCapClass_vadd`). -/
def OrbitCapClass (x : contractiblePeriodicSolutions X 1) : Type :=
  SphericalCapClass ω c (orbitLoop x)

namespace OrbitCapClass

variable {ω c} {x : contractiblePeriodicSolutions X 1}

/-- The identification of the cap classes of an orbit with the cap classes of its loop. -/
def toSphericalCapClass : OrbitCapClass ω c x ≃ SphericalCapClass ω c (orbitLoop x) :=
  Equiv.refl _

instance : VSub (SphericalPeriodGroup ω c) (OrbitCapClass ω c x) :=
  ⟨fun q' q ↦ -(toSphericalCapClass q' -ᵥ toSphericalCapClass q)⟩

/-- Two orbit cap classes differ by minus the class by which the corresponding cap classes of the
loop differ. -/
theorem vsub_def (q' q : OrbitCapClass ω c x) :
    q' -ᵥ q = -(toSphericalCapClass q' -ᵥ toSphericalCapClass q) :=
  (rfl)

/-- An orbit cap class differs from itself by zero. Unlike the torsor lemma `vsub_self`, this needs
no path-connectedness. -/
@[simp]
protected theorem vsub_self (q : OrbitCapClass ω c x) : q -ᵥ q = 0 := by
  rw [vsub_def, SphericalCapClass.vsub_self, neg_zero]

/-- Two orbit cap classes differ by zero exactly when they are equal. Unlike the torsor lemma
`vsub_eq_zero_iff_eq`, this needs no path-connectedness. -/
protected theorem vsub_eq_zero_iff_eq {q' q : OrbitCapClass ω c x} : q' -ᵥ q = 0 ↔ q' = q := by
  rw [vsub_def, neg_eq_zero, SphericalCapClass.vsub_eq_zero_iff_eq,
    toSphericalCapClass.injective.eq_iff]

/-- The classes of the period group by which orbit cap classes differ add up. Unlike the torsor
lemma `vsub_add_vsub_cancel`, this needs no path-connectedness. -/
@[simp]
protected theorem vsub_add_vsub_cancel (q₁ q₂ q₃ : OrbitCapClass ω c x) :
    (q₁ -ᵥ q₂) + (q₂ -ᵥ q₃) = q₁ -ᵥ q₃ := by
  rw [vsub_def, vsub_def, vsub_def, ← neg_add, SphericalCapClass.vsub_add_vsub_cancel]

/-- Every contractible orbit has a cap class, since its loop is null-homotopic. -/
instance : Nonempty (OrbitCapClass ω c x) :=
  ⟨toSphericalCapClass.symm (SphericalCapClass.mk ω c (Classical.arbitrary (RawCap (orbitLoop x))))⟩

section CongrOrbit

variable {X' : ℝ → (x : M) → TangentSpace I x} {x' : contractiblePeriodicSolutions X' 1}

/-- The identification of the cap classes of two orbits which are the same curve in `M`. The orbits
may be solutions of different fields, so that they are not equal as terms. On the cap classes of the
loops it is `TauCeti.Floer.SphericalCapClass.congrLoop`. -/
def congrOrbit (h : ∀ t, x'.val t = x.val t) : OrbitCapClass ω c x ≃ OrbitCapClass ω c x' :=
  toSphericalCapClass.trans ((SphericalCapClass.congrLoop (h 0).symm fun t ↦ by
    rw [orbitLoop_apply, orbitLoop_apply, h]).trans toSphericalCapClass.symm)

/-- The identification of the cap classes of two orbits which are the same curve is computed on the
cap classes of the loops by `TauCeti.Floer.SphericalCapClass.congrLoop`. -/
@[simp]
theorem toSphericalCapClass_congrOrbit (h : ∀ t, x'.val t = x.val t) (q : OrbitCapClass ω c x) :
    toSphericalCapClass (congrOrbit h q) = SphericalCapClass.congrLoop (h 0).symm
      (fun t ↦ by rw [orbitLoop_apply, orbitLoop_apply, h]) (toSphericalCapClass q) :=
  Equiv.apply_symm_apply _ _

/-- From an orbit to itself, `TauCeti.Floer.OrbitCapClass.congrOrbit` is the identity. -/
@[simp]
theorem congrOrbit_refl (h : ∀ t, x.val t = x.val t) (q : OrbitCapClass ω c x) :
    congrOrbit h q = q :=
  toSphericalCapClass.injective (by
    rw [toSphericalCapClass_congrOrbit, SphericalCapClass.congrLoop_refl])

/-- Identifying the cap classes of orbits which are the same curve twice is identifying them
once. -/
@[simp]
theorem congrOrbit_trans {X'' : ℝ → (x : M) → TangentSpace I x}
    {x'' : contractiblePeriodicSolutions X'' 1} (h : ∀ t, x'.val t = x.val t)
    (h' : ∀ t, x''.val t = x'.val t) (q : OrbitCapClass ω c x) :
    congrOrbit h' (congrOrbit h q) = congrOrbit (fun t ↦ (h' t).trans (h t)) q :=
  toSphericalCapClass.injective (by
    rw [toSphericalCapClass_congrOrbit, toSphericalCapClass_congrOrbit,
      toSphericalCapClass_congrOrbit, SphericalCapClass.congrLoop_trans])

/-- The inverse of the identification of the cap classes of two orbits which are the same curve is
the identification in the other direction. -/
@[simp]
theorem congrOrbit_symm (h : ∀ t, x'.val t = x.val t) :
    (congrOrbit (ω := ω) (c := c) h).symm = congrOrbit fun t ↦ (h t).symm :=
  Equiv.ext fun q ↦ (congrOrbit h).injective (by
    rw [Equiv.apply_symm_apply, congrOrbit_trans, congrOrbit_refl])

/-- Identifying the cap classes of orbits which are the same curve preserves the classes by which
they differ. -/
@[simp]
theorem congrOrbit_vsub_congrOrbit (h : ∀ t, x'.val t = x.val t) (q' q : OrbitCapClass ω c x) :
    congrOrbit h q' -ᵥ congrOrbit h q = q' -ᵥ q := by
  rw [vsub_def, vsub_def, toSphericalCapClass_congrOrbit, toSphericalCapClass_congrOrbit,
    SphericalCapClass.congrLoop_vsub_congrLoop]

end CongrOrbit

variable [PathConnectedSpace M]

instance : VAdd (SphericalPeriodGroup ω c) (OrbitCapClass ω c x) :=
  ⟨fun B q ↦ toSphericalCapClass.symm ((-B) +ᵥ toSphericalCapClass q)⟩

/-- **Recapping with the orientation of discs.** Gluing `B` to an orbit cap class is gluing `-B`
to the corresponding cap class of the loop. -/
@[simp]
theorem toSphericalCapClass_vadd (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x) :
    toSphericalCapClass (B +ᵥ q) = (-B) +ᵥ toSphericalCapClass q :=
  Equiv.apply_symm_apply _ _

/-- Identifying the cap classes of orbits which are the same curve commutes with recapping. -/
@[simp]
theorem congrOrbit_vadd {X' : ℝ → (x : M) → TangentSpace I x}
    {x' : contractiblePeriodicSolutions X' 1} (h : ∀ t, x'.val t = x.val t)
    (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x) :
    congrOrbit h (B +ᵥ q) = B +ᵥ congrOrbit h q :=
  toSphericalCapClass.injective (by
    simp only [toSphericalCapClass_congrOrbit, toSphericalCapClass_vadd,
      SphericalCapClass.congrLoop_vadd])

instance : AddTorsor (SphericalPeriodGroup ω c) (OrbitCapClass ω c x) where
  vadd B q := B +ᵥ q
  zero_vadd q := toSphericalCapClass.injective (by simp)
  add_vadd B B' q := toSphericalCapClass.injective (by
    simp only [toSphericalCapClass_vadd, neg_add, add_vadd])
  vsub q' q := q' -ᵥ q
  vsub_vadd' q' q := toSphericalCapClass.injective (by simp [vsub_def])
  vadd_vsub' B q := by simp [vsub_def]
  nonempty := inferInstance

end OrbitCapClass

/-! ### Capped orbits and their action -/

/-- The **capped contractible `1`-periodic orbits** of `X`: pairs of a contractible orbit and a cap
class of it, with the orientation of discs. They are the generators of the capped Floer complex. -/
abbrev CappedOrbit (X : ℝ → (x : M) → TangentSpace I x) : Type :=
  Σ x : contractiblePeriodicSolutions X 1, OrbitCapClass ω c x

variable {ω c} in
/-- **Equality of capped orbits.** Two capped orbits of the same field are equal if the orbits are
the same curve and the cap classes correspond under the identification
`TauCeti.Floer.OrbitCapClass.congrOrbit` of the cap classes of the two orbits. -/
theorem CappedOrbit.ext_of_congrOrbit {p p' : CappedOrbit ω c X}
    (h : ∀ t, p'.1.val t = p.1.val t) (h' : OrbitCapClass.congrOrbit h p.2 = p'.2) : p = p' := by
  obtain ⟨x, q⟩ := p
  obtain ⟨x', q'⟩ := p'
  obtain rfl : x = x' := Subtype.ext (funext fun t ↦ (h t).symm)
  rw [OrbitCapClass.congrOrbit_refl] at h'
  exact congrArg _ h'

namespace CappedOrbit

variable {ω c} [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
  (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a) (Ham : ℝ → M → ℝ)

/-- The **capped action** of a capped orbit `⟨x, q⟩`, for a closed `C¹` two-form `σ` whose
integral over spheres is `ω` of their Hurewicz classes (`hω`) and a time-dependent Hamiltonian
`Ham`: the capped action `∫ D^* σ + ∫₀¹ Ham(t, x(t)) dt` of the discs `D` of the class `q`
(`TauCeti.Floer.SphericalCapClass.action`, characterized by
`TauCeti.Floer.CappedOrbit.action_mk_homotopyClass`). -/
def action (p : CappedOrbit ω c X) : ℝ :=
  SphericalCapClass.action hσ hdσ (hω (p.1.val 0)) Ham (exists_isSmoothBasedCap_orbitLoop hX p.1)
    (OrbitCapClass.toSphericalCapClass p.2)

/-- The action of a capped orbit is the action of its cap class
(`TauCeti.Floer.SphericalCapClass.action`). -/
theorem action_def (p : CappedOrbit ω c X) :
    action hX hσ hdσ hω Ham p = SphericalCapClass.action hσ hdσ (hω (p.1.val 0)) Ham
      (exists_isSmoothBasedCap_orbitLoop hX p.1) (OrbitCapClass.toSphericalCapClass p.2) :=
  (rfl)

/-- **The action of a smooth cap.** On the cap class of a smooth based cap `u` of the orbit `x`,
the action is the capped action of `x` with the disc swept by `u` from its centre to `x`. -/
theorem action_mk_homotopyClass {x : contractiblePeriodicSolutions X 1} {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    action hX hσ hdσ hω Ham
        ⟨x, OrbitCapClass.toSphericalCapClass.symm (SphericalCapClass.mk ω c hu.homotopyClass)⟩ =
      cappedLoopAction σ Ham (fun t ↦ u (0, t)) (u ∘ Prod.map (fun s ↦ 1 - s) id) := by
  rw [action_def, Equiv.apply_symm_apply, SphericalCapClass.action_mk,
    ← RawCap.action_homotopyClass hσ hdσ Ham hu]

/-- **Two capped orbits of the same orbit differ by a class of the period group**, and their
actions by its area. -/
theorem action_sub_action (x : contractiblePeriodicSolutions X 1) (q' q : OrbitCapClass ω c x) :
    action hX hσ hdσ hω Ham ⟨x, q'⟩ - action hX hσ hdσ hω Ham ⟨x, q⟩ =
      PeriodGroup.area _ _ (q' -ᵥ q) := by
  rw [action_def, action_def, SphericalCapClass.action_sub_action, OrbitCapClass.vsub_def, map_neg]

variable [PathConnectedSpace M]

/-- **The recapping law.** Gluing a class `B` of the period group to the disc of a capped orbit
raises its action by the area of `B`. In the form taken by the completed combinations
`TauCeti.NovikovModule` over the Floer Novikov ring `TauCeti.Floer.NovikovRing`, whose periods are
minus the area, this reads `F ⟨x, B +ᵥ q⟩ = F ⟨x, q⟩ - (-area) B`. -/
@[simp]
theorem action_vadd (x : contractiblePeriodicSolutions X 1) (B : SphericalPeriodGroup ω c)
    (q : OrbitCapClass ω c x) :
    action hX hσ hdσ hω Ham ⟨x, B +ᵥ q⟩ =
      action hX hσ hdσ hω Ham ⟨x, q⟩ + PeriodGroup.area _ _ B := by
  rw [action_def, action_def, OrbitCapClass.toSphericalCapClass_vadd,
    SphericalCapClass.action_vadd, map_neg, neg_neg, add_comm]

end CappedOrbit

/-! ### The Conley–Zehnder index of a capped orbit -/

namespace CappedOrbit

variable {ω c} [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {Ham : ℝ → M → ℝ}
  (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t)) (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-- The **Conley–Zehnder index of a capped orbit** `⟨x, q⟩` of the Hamiltonian vector fields `X t`
of `Ham t` for a symplectic form `σ`, when `c` is the first Chern number of `σ` on spherical
classes (`hc`): the Conley–Zehnder index (`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex`)
of the linearized flow along the loop of `x` (`TauCeti.orbitLinearizedFlow`), read in a symplectic
frame that extends over the discs of the class `q`. It is characterized on the class of a smooth
cap by `TauCeti.Floer.CappedOrbit.conleyZehnderIndex_mk_homotopyClass`. It is read in bases in
which `σ` has the matrix `J`, the opposite sign to the index in the complex coordinates of `ℂⁿ`, so
it is the grading `μ` itself rather than `-μ`. -/
def conleyZehnderIndex (p : CappedOrbit ω c X) : ℝ :=
  SphericalCapClass.conleyZehnderIndex hσ.isNondegenerate (hc (p.1.val 0))
    (exists_isSmoothBasedCap_orbitLoop hX p.1)
    (continuous_orbitLinearizedFlow (hX.of_le (by simp)) p.1)
    (SmoothTwoForm.eval₂_orbitLinearizedFlow hσ.isClosed hXH hHam (hX.of_le (by simp)) p.1)
    (OrbitCapClass.toSphericalCapClass p.2)

/-- The Conley–Zehnder index of a capped orbit is the index of its cap class
(`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex`). -/
theorem conleyZehnderIndex_def (p : CappedOrbit ω c X) :
    conleyZehnderIndex hX hσ hXH hHam hc p =
      SphericalCapClass.conleyZehnderIndex hσ.isNondegenerate (hc (p.1.val 0))
        (exists_isSmoothBasedCap_orbitLoop hX p.1)
        (continuous_orbitLinearizedFlow (hX.of_le (by simp)) p.1)
        (SmoothTwoForm.eval₂_orbitLinearizedFlow hσ.isClosed hXH hHam (hX.of_le (by simp)) p.1)
        (OrbitCapClass.toSphericalCapClass p.2) :=
  (rfl)

/-- **The index of a smooth cap.** On the cap class of a smooth based cap `u` of the orbit `x`,
the Conley–Zehnder index is the index of the linearized flow along the capped loop `(x, u)`
(`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex`). -/
theorem conleyZehnderIndex_mk_homotopyClass {x : contractiblePeriodicSolutions X 1}
    {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    conleyZehnderIndex hX hσ hXH hHam hc
        ⟨x, OrbitCapClass.toSphericalCapClass.symm (SphericalCapClass.mk ω c hu.homotopyClass)⟩ =
      hu.conleyZehnderIndex hσ.isNondegenerate
        (continuous_orbitLinearizedFlow (hX.of_le (by simp)) x)
        (SmoothTwoForm.eval₂_orbitLinearizedFlow hσ.isClosed hXH hHam (hX.of_le (by simp)) x) := by
  rw [conleyZehnderIndex_def, Equiv.apply_symm_apply, SphericalCapClass.conleyZehnderIndex_mk,
    RawCap.conleyZehnderIndex_homotopyClass]

/-- **Two capped orbits of the same orbit differ by a class of the period group**, and their
Conley–Zehnder indices by its degree `2 c₁`. -/
theorem conleyZehnderIndex_sub_conleyZehnderIndex (x : contractiblePeriodicSolutions X 1)
    (q' q : OrbitCapClass ω c x) :
    conleyZehnderIndex hX hσ hXH hHam hc ⟨x, q'⟩ - conleyZehnderIndex hX hσ hXH hHam hc ⟨x, q⟩ =
      (PeriodGroup.degree _ _ (q' -ᵥ q) : ℝ) := by
  rw [conleyZehnderIndex_def, conleyZehnderIndex_def,
    SphericalCapClass.conleyZehnderIndex_sub_conleyZehnderIndex, OrbitCapClass.vsub_def, map_neg,
    Int.cast_neg]

/-- **A capped orbit is determined by its action and its Conley–Zehnder index.** For a closed `C¹`
two-form `α` whose integral over every sphere is the value of `ω` on its Hurewicz class, for
instance `σ` itself when `ω` is its area, two capped orbits of the same orbit are equal exactly
when they have the same capped action and the same Conley–Zehnder index. -/
theorem eq_iff_action_eq_and_conleyZehnderIndex_eq [CompactSpace M]
    {α : RoughForm I M ℝ 2} (hα : IsSmoothForm I 1 α) (hdα : mextDeriv α = 0)
    (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hα hdα a)
    {x : contractiblePeriodicSolutions X 1} {q' q : OrbitCapClass ω c x} :
    q' = q ↔ action hX hα hdα hω Ham ⟨x, q'⟩ = action hX hα hdα hω Ham ⟨x, q⟩ ∧
      conleyZehnderIndex hX hσ hXH hHam hc ⟨x, q'⟩ =
        conleyZehnderIndex hX hσ hXH hHam hc ⟨x, q⟩ := by
  rw [action_def, action_def, conleyZehnderIndex_def, conleyZehnderIndex_def,
    ← SphericalCapClass.eq_iff_action_eq_and_conleyZehnderIndex_eq, Equiv.apply_eq_iff_eq]

/-- The **grading** of a capped orbit: the nearest integer to its Conley–Zehnder index
(`TauCeti.Floer.SphericalCapClass.grading` of its cap class). At a nondegenerate orbit it is the
index itself (`TauCeti.Floer.CappedOrbit.grading_eq_conleyZehnderIndex`); it is the grading `μ` of
the generators of the capped Floer complex. -/
def grading (p : CappedOrbit ω c X) : ℤ :=
  SphericalCapClass.grading hσ.isNondegenerate (hc (p.1.val 0))
    (exists_isSmoothBasedCap_orbitLoop hX p.1)
    (continuous_orbitLinearizedFlow (hX.of_le (by simp)) p.1)
    (SmoothTwoForm.eval₂_orbitLinearizedFlow hσ.isClosed hXH hHam (hX.of_le (by simp)) p.1)
    (OrbitCapClass.toSphericalCapClass p.2)

/-- The grading of a capped orbit is the grading of its cap class
(`TauCeti.Floer.SphericalCapClass.grading`). -/
theorem grading_def (p : CappedOrbit ω c X) :
    grading hX hσ hXH hHam hc p =
      SphericalCapClass.grading hσ.isNondegenerate (hc (p.1.val 0))
        (exists_isSmoothBasedCap_orbitLoop hX p.1)
        (continuous_orbitLinearizedFlow (hX.of_le (by simp)) p.1)
        (SmoothTwoForm.eval₂_orbitLinearizedFlow hσ.isClosed hXH hHam (hX.of_le (by simp)) p.1)
        (OrbitCapClass.toSphericalCapClass p.2) :=
  (rfl)

/-- The grading of a capped orbit is the nearest integer to its Conley–Zehnder index. -/
theorem grading_eq_round (p : CappedOrbit ω c X) :
    grading hX hσ hXH hHam hc p = round (conleyZehnderIndex hX hσ hXH hHam hc p) :=
  SphericalCapClass.grading_def _ _ _ _ _ _

/-- **At a nondegenerate orbit the grading is the Conley–Zehnder index.** If `x 0` is a
nondegenerate fixed point of the return map `φ_{0,1}` of the flow, the grading of every capped
orbit `⟨x, q⟩` is its Conley–Zehnder index. -/
theorem grading_eq_conleyZehnderIndex (p : CappedOrbit ω c X)
    (hp : IsNondegenerateFixedPt I (timeDependentFlowOf X 0 1) (p.1.val 0)) :
    (grading hX hσ hXH hHam hc p : ℝ) = conleyZehnderIndex hX hσ hXH hHam hc p :=
  SphericalCapClass.grading_eq _ _ _ _ _ (orbitLinearizedFlow_zero _ p.1)
    ((isNondegenerateFixedPt_iff_orbitLinearizedFlow (hX.of_le (by simp)) p.1).1 hp) _

/-- **The parity of the grading.** If the differential of the return map `φ_{0,1}` at `x 0` is an
endomorphism `P` of `T_(x 0) M` without the eigenvalue `1`, then `(-1) ^ (n + μ) = sign det (1 - P)`
for the grading `μ` of every capped orbit `⟨x, q⟩`, where `2 n` is the dimension of `M`. So the
parity of `n + μ` depends only on the orbit. -/
theorem negOnePow_add_grading (p : CappedOrbit ω c X)
    {P : TangentSpace I (p.1.val 0) →ₗ[ℝ] TangentSpace I (p.1.val 0)}
    (hP : ∀ v, mfderiv I I (timeDependentFlowOf X 0 1) (p.1.val 0) v = P v)
    (hPdet : LinearMap.det (1 - P) ≠ 0) :
    ((((Module.finrank ℝ E / 2 : ℕ) : ℤ) + grading hX hσ hXH hHam hc p).negOnePow : ℤ) =
      SignType.sign (LinearMap.det (1 - P)) :=
  SphericalCapClass.negOnePow_add_grading _ _ _ _ _ (orbitLinearizedFlow_zero _ p.1)
    (fun v ↦ (orbitLinearizedFlow_apply _ p.1 1 v).trans (hP v)) hPdet _

/-- **Two capped orbits of the same orbit differ by a class of the period group**, and their
gradings by its degree `2 c₁`. -/
theorem grading_sub_grading (x : contractiblePeriodicSolutions X 1)
    (q' q : OrbitCapClass ω c x) :
    grading hX hσ hXH hHam hc ⟨x, q'⟩ - grading hX hσ hXH hHam hc ⟨x, q⟩ =
      PeriodGroup.degree _ _ (q' -ᵥ q) := by
  rw [grading_def, grading_def, SphericalCapClass.grading_sub_grading, OrbitCapClass.vsub_def,
    map_neg]

/-- **A capped orbit is determined by its action and its grading.** For a closed `C¹` two-form `α`
whose integral over every sphere is the value of `ω` on its Hurewicz class, for instance `σ` itself
when `ω` is its area, two capped orbits of the same orbit are equal exactly when they have the same
capped action and the same grading. -/
theorem eq_iff_action_eq_and_grading_eq [CompactSpace M]
    {α : RoughForm I M ℝ 2} (hα : IsSmoothForm I 1 α) (hdα : mextDeriv α = 0)
    (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hα hdα a)
    {x : contractiblePeriodicSolutions X 1} {q' q : OrbitCapClass ω c x} :
    q' = q ↔ action hX hα hdα hω Ham ⟨x, q'⟩ = action hX hα hdα hω Ham ⟨x, q⟩ ∧
      grading hX hσ hXH hHam hc ⟨x, q'⟩ = grading hX hσ hXH hHam hc ⟨x, q⟩ := by
  rw [action_def, action_def, grading_def, grading_def,
    ← SphericalCapClass.eq_iff_action_eq_and_grading_eq, Equiv.apply_eq_iff_eq]

variable [PathConnectedSpace M]

/-- **The recapping law.** Gluing a class `B` of the period group to the disc of a capped orbit
raises its Conley–Zehnder index by the degree `2 c₁(B)` of `B`, as it raises its action by the area
of `B` (`TauCeti.Floer.CappedOrbit.action_vadd`). -/
@[simp]
theorem conleyZehnderIndex_vadd (x : contractiblePeriodicSolutions X 1)
    (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x) :
    conleyZehnderIndex hX hσ hXH hHam hc ⟨x, B +ᵥ q⟩ =
      conleyZehnderIndex hX hσ hXH hHam hc ⟨x, q⟩ + PeriodGroup.degree _ _ B := by
  rw [conleyZehnderIndex_def, conleyZehnderIndex_def, OrbitCapClass.toSphericalCapClass_vadd,
    SphericalCapClass.conleyZehnderIndex_vadd, map_neg, Int.cast_neg, neg_neg, add_comm]

/-- **The recapping law of the grading.** Gluing a class `B` of the period group to the disc of a
capped orbit raises its grading by the degree `2 c₁(B)` of `B`, as it raises its action by the area
of `B` (`TauCeti.Floer.CappedOrbit.action_vadd`). -/
@[simp]
theorem grading_vadd (x : contractiblePeriodicSolutions X 1) (B : SphericalPeriodGroup ω c)
    (q : OrbitCapClass ω c x) :
    grading hX hσ hXH hHam hc ⟨x, B +ᵥ q⟩ =
      grading hX hσ hXH hHam hc ⟨x, q⟩ + PeriodGroup.degree _ _ B := by
  rw [grading_def, grading_def, OrbitCapClass.toSphericalCapClass_vadd,
    SphericalCapClass.grading_vadd, map_neg, neg_neg, add_comm]

end CappedOrbit

/-! ### The capped orbits of a Hamiltonian -/

namespace CappedOrbit

variable {ω c} [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {hσ₁ : IsSmoothForm I 1 σ.val}
  {hdσ : mextDeriv σ.val = 0} {Ham : ℝ → M → ℝ} (hσ : σ.IsSymplectic)
  (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ₁ hdσ a)
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
  (hHam : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Ham))

/-- The capped action (`TauCeti.Floer.CappedOrbit.action`) of the capped contractible one-periodic
orbits of a smooth Hamiltonian `Ham`, for the symplectic form `σ` and a homomorphism `ω` on
`H₂(M; ℤ)` which is the integral of `σ` on spherical classes. -/
abbrev hamiltonianAction (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (Ham t)) : ℝ :=
  action (X := fun t ↦ σ.hamiltonianVectorField (Ham t))
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHam) hσ₁ hdσ hω Ham p

/-- The grading (`TauCeti.Floer.CappedOrbit.grading`) of the capped contractible one-periodic orbits
of a smooth Hamiltonian `Ham`, for the symplectic form `σ` and a homomorphism `c` on `H₂(M; ℤ)`
which is the first Chern number of `σ` on spherical classes. -/
abbrev hamiltonianGrading (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (Ham t)) : ℤ :=
  grading (X := fun t ↦ σ.hamiltonianVectorField (Ham t))
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHam) hσ
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun _ ↦ hHam.along_snd.of_le (by simp)) hc p

/-- **The parity of the grading does not depend on the cap**: two cap classes of an orbit differ by
a spherical class, whose degree is twice its first Chern number. -/
theorem even_hamiltonianGrading_sub
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Ham t)) 1}
    (q q' : OrbitCapClass ω c x) :
    Even (hamiltonianGrading hσ hc hHam ⟨x, q⟩ - hamiltonianGrading hσ hc hHam ⟨x, q'⟩) := by
  rw [hamiltonianGrading, hamiltonianGrading, grading_sub_grading]
  exact PeriodGroup.even_degree _ _ _

variable [PathConnectedSpace M] in
/-- **The recapping law of the action of a Hamiltonian**, in the form in which it makes the
completed combinations of capped orbits (`TauCeti.NovikovModule`) a module over the Floer Novikov
ring `TauCeti.Floer.NovikovRing`, whose periods are minus the area:
`A ⟨x, B +ᵥ κ⟩ = A ⟨x, κ⟩ - (-area) B`. -/
theorem hamiltonianAction_vadd_eq_sub
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Ham t)) 1)
    (B : SphericalPeriodGroup ω c) (κ : OrbitCapClass ω c x) :
    hamiltonianAction hσ hω hHam ⟨x, B +ᵥ κ⟩ =
      hamiltonianAction hσ hω hHam ⟨x, κ⟩ - (-PeriodGroup.area _ _) B := by
  simp [hamiltonianAction]

/-- **The recapping law of the grading of a Hamiltonian**: the gradings of two cap classes `q, q'`
of an orbit differ by twice the first Chern number of the class `q -ᵥ q'` of the period group. -/
theorem hamiltonianGrading_sub_hamiltonianGrading
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Ham t)) 1}
    (q q' : OrbitCapClass ω c x) :
    hamiltonianGrading hσ hc hHam ⟨x, q⟩ - hamiltonianGrading hσ hc hHam ⟨x, q'⟩ =
      2 * PeriodGroup.chern _ _ (q -ᵥ q') :=
  (grading_sub_grading _ _ _ _ _ _ _ _).trans (PeriodGroup.degree_apply _ _ _)

end CappedOrbit

/-! ### Reflected capped orbits -/

namespace CappedOrbit

variable {ω c} {X' : ℝ → (x : M) → TangentSpace I x} (hX'X : ∀ t y, X' t y = -X (1 - t) y)

/-- The **reflected capped orbit** of a capped orbit `⟨x, q⟩` of `X`, for the reflected field
`X' t = -X (1 - t)`: the reflected orbit `t ↦ x (1 - t)` (`TauCeti.reflectOrbit`) with the
reflected cap class (`TauCeti.Floer.SphericalCapClass.reflect`), read as a cap class of the loop
of the reflected orbit (`TauCeti.Floer.SphericalCapClass.congrLoop`). For the Hamiltonian vector
fields of `H`, `X'` is the field of the reflected Hamiltonian `H∨ t = -H (1 - t)`, and reflection
reverses the action (`TauCeti.Floer.CappedOrbit.action_reflect`) and the Conley–Zehnder index
(`TauCeti.Floer.CappedOrbit.conleyZehnderIndex_reflect`). -/
def reflect (p : CappedOrbit ω c X) : CappedOrbit ω c X' :=
  ⟨reflectOrbit hX'X p.1, OrbitCapClass.toSphericalCapClass.symm
    (SphericalCapClass.congrLoop (reflectOrbit_apply_zero hX'X p.1).symm
      (fun t ↦ (orbitLoop_reflectOrbit_apply hX'X p.1 t).symm)
      (SphericalCapClass.reflect (OrbitCapClass.toSphericalCapClass p.2)))⟩

/-- The orbit of the reflected capped orbit is the reflected orbit. -/
@[simp]
theorem reflect_fst (p : CappedOrbit ω c X) : (reflect hX'X p).1 = reflectOrbit hX'X p.1 :=
  (rfl)

/-- The reflected capped orbit is the reflected orbit with the reflected cap class, read as a cap
class of the loop of the reflected orbit. -/
theorem reflect_def (p : CappedOrbit ω c X) :
    reflect hX'X p = ⟨reflectOrbit hX'X p.1, OrbitCapClass.toSphericalCapClass.symm
      (SphericalCapClass.congrLoop (reflectOrbit_apply_zero hX'X p.1).symm
        (fun t ↦ (orbitLoop_reflectOrbit_apply hX'X p.1 t).symm)
        (SphericalCapClass.reflect (OrbitCapClass.toSphericalCapClass p.2)))⟩ :=
  (rfl)

/-- **Reflection reverses recapping of capped orbits.** Reflecting the capped orbit `⟨x, B +ᵥ q⟩`
gives the reflected capped orbit of `⟨x, q⟩`, whose orbit is the reflected orbit
(`TauCeti.Floer.CappedOrbit.reflect_fst`), recapped by `-B`. -/
@[simp]
theorem reflect_vadd [PathConnectedSpace M] (x : contractiblePeriodicSolutions X 1)
    (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x) :
    reflect hX'X ⟨x, B +ᵥ q⟩ = ⟨(reflect hX'X ⟨x, q⟩).1, -B +ᵥ (reflect hX'X ⟨x, q⟩).2⟩ := by
  rw [reflect_def, reflect_def]
  refine Sigma.ext rfl (heq_of_eq (OrbitCapClass.toSphericalCapClass.injective ?_))
  simp only [Equiv.apply_symm_apply, OrbitCapClass.toSphericalCapClass_vadd,
    SphericalCapClass.reflect_vadd, SphericalCapClass.congrLoop_vadd, neg_neg]

/-- **Reflecting capped orbits is an involution.** Reflecting the reflected capped orbit, a capped
orbit of `X'`, gives back the capped orbit; the field reflected from `X'` is `X` again
(`TauCeti.reflectOrbit_reflectOrbit`). So reflection is a bijection between the generators of the
capped complexes of `X` and of `X'`. -/
@[simp]
theorem reflect_reflect (p : CappedOrbit ω c X) :
    reflect (X' := X) (fun t y ↦ by rw [hX'X, sub_sub_cancel, neg_neg]) (reflect hX'X p) = p := by
  rw [reflect_def, reflect_def]
  simp only [Equiv.apply_symm_apply, SphericalCapClass.reflect_congrLoop,
    SphericalCapClass.reflect_reflect]
  rw [SphericalCapClass.glue_eqToHom (Path.symm_symm _), SphericalCapClass.congrLoop_trans,
    SphericalCapClass.congrLoop_trans]
  -- The cap classes are identified along the equal loops, by `OrbitCapClass.congrOrbit`.
  exact (ext_of_congrOrbit (fun t ↦ congrArg (·.val t) (reflectOrbit_reflectOrbit hX'X p.1))
    rfl).symm

section Action

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
  {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
  (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)

/-- **The action of the reflected capped orbit.** For the reflected Hamiltonian
`Ham' t = -Ham (1 - t)`, the capped action of the reflected capped orbit is minus the capped action
of the capped orbit: `A_{H∨}(reflected x) = -A_H(x)`. -/
theorem action_reflect {Ham Ham' : ℝ → M → ℝ} (hHam' : ∀ t y, Ham' t y = -Ham (1 - t) y)
    (p : CappedOrbit ω c X) :
    action hX' hσ hdσ hω Ham' (reflect hX'X p) = -action hX hσ hdσ hω Ham p := by
  have hcap : ∃ u, IsSmoothBasedCap I (orbitLoop p.1).symm u :=
    ⟨_, (exists_isSmoothBasedCap_orbitLoop hX p.1).choose_spec.comp_prodMap_neg⟩
  rw [reflect_def, action_def, action_def, Equiv.apply_symm_apply,
    SphericalCapClass.action_congrLoop (hω _) Ham' hcap,
    SphericalCapClass.action_reflect _ _ _ hHam']

end Action

section ConleyZehnder

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {Ham Ham' : ℝ → M → ℝ}
  (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t)) (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t))
  (hXH' : ∀ t, σ.IsHamiltonianVectorField (Ham' t) (X' t))
  (hHam' : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham' t))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-- **The Conley–Zehnder index of the reflected capped orbit.** If the suspension of `X` is
complete, as on a compact manifold, the Conley–Zehnder index of the reflected capped orbit, for the
reflected field `X' t = -X (1 - t)`, is minus the index of the capped orbit:
`CZ(H∨, reflected cap) = -CZ(H, cap)`. The linearized flow along the reflected orbit is
`Φ'(t) = Φ(1 - t) ∘ Φ(1)⁻¹` (`TauCeti.orbitLinearizedFlow_reflectOrbit_apply`). -/
theorem conleyZehnderIndex_reflect
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X)) (p : CappedOrbit ω c X) :
    conleyZehnderIndex hX' hσ hXH' hHam' hc (reflect hX'X p) =
      -conleyZehnderIndex hX hσ hXH hHam hc p := by
  rw [reflect_def, conleyZehnderIndex_def, conleyZehnderIndex_def, Equiv.apply_symm_apply]
  exact SphericalCapClass.conleyZehnderIndex_congrLoop_reflect _ _ _ _ _ _ _ (hc _) _
    (orbitLinearizedFlow_zero _ p.1) _ _
    (orbitLinearizedFlow_reflectOrbit_apply (hX.of_le (by simp)) hcomplete (hX'.of_le (by simp))
      hX'X p.1) _

/-- **The grading of the reflected capped orbit.** At a nondegenerate orbit, if the suspension of
`X` is complete, the grading of the reflected capped orbit is minus the grading of the capped
orbit: `μ_{H∨}(reflected cap) = -μ_H(cap)`. -/
theorem grading_reflect
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X)) (p : CappedOrbit ω c X)
    (hp : IsNondegenerateFixedPt I (timeDependentFlowOf X 0 1) (p.1.val 0)) :
    grading hX' hσ hXH' hHam' hc (reflect hX'X p) = -grading hX hσ hXH hHam hc p := by
  rw [grading_eq_round, conleyZehnderIndex_reflect hX'X hX hX' hσ hXH hHam hXH' hHam' hc hcomplete,
    ← grading_eq_conleyZehnderIndex hX hσ hXH hHam hc p hp, ← Int.cast_neg, round_intCast]

end ConleyZehnder

end CappedOrbit

end TauCeti.Floer
