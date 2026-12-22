/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Base change of lattices over `B[1/n]` along ring maps

Let `n` be a natural number and `f : B →+* B'` a map of commutative rings such that `n` is a
nonzerodivisor of `B'`, so that `B'` embeds in `B'[1/n]`. A finite projective `B`-lattice `Λ` in
`B[1/n]^ι` then has a base change `Λ.awayNatCastBaseChange f`: the `B'`-span of the image of `Λ`
under the coordinatewise map `B[1/n]^ι → B'[1/n]^ι` induced by `f`
(`Localization.awayNatCastMap n f`). This is `TauCeti.ProjectiveLattice.baseChange` for the
algebra structures defined by `f`, so it is again a finite projective lattice, isomorphic to
`B' ⊗[B] Λ`.

Unlike `TauCeti.ProjectiveLattice.baseChange`, which takes the algebra structures as instances,
this operation is indexed by ring maps, and it is strictly functorial: base change along the
identity is the identity, and base change along `g ∘ f` is base change along `f` followed by
base change along `g`. It carries the standard lattice to the standard lattice, commutes with the
action of `GL ι (B[1/n])`, and preserves the pole bounds `s • Λ ⊆ Λ'` with the image of `s`, in
particular the bounds `TauCeti.ProjectiveLattice.IsBoundedBy` relative to the standard lattice.

For `B = W(R)` the Witt vectors of a reduced ring `R` of characteristic `p` and `n = p`, these are
the transition maps of the functor of lattices of the Witt vector affine Grassmannian of `GL_n`.

## Main declarations

* `TauCeti.ProjectiveLattice.awayNatCastBaseChange`: base change of a lattice in `B[1/n]^ι` along
  `f : B →+* B'`.
* `TauCeti.ProjectiveLattice.toSubmodule_awayNatCastBaseChange`: it is the `B'`-span of the
  coordinatewise image of the lattice.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_id`,
  `TauCeti.ProjectiveLattice.awayNatCastBaseChange_comp`: functoriality.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_standard`: the standard lattice is preserved.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_GL_smul`: compatibility with `GL ι (B[1/n])`.
* `TauCeti.ProjectiveLattice.smul_mem_awayNatCastBaseChange`,
  `TauCeti.ProjectiveLattice.IsBoundedBy.awayNatCastBaseChange`: pole bounds are preserved.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§8–9.
-/

public section

open Matrix
open scoped nonZeroDivisors

namespace TauCeti.ProjectiveLattice

variable {B B' B'' : Type*} [CommRing B] [CommRing B'] [CommRing B''] {n : ℕ} {ι : Type*}

/-- The algebra structures on `B'` and `B'[1/n]` defined by a ring map `f : B →+* B'` make
`B'[1/n]` a localization of `B'` at the image of the powers of `n`, compatibly with `B[1/n]`.
These are the instances `TauCeti.ProjectiveLattice.baseChange` needs. -/
private theorem awayNatCast_baseChange_instances (f : B →+* B') :
    letI := f.toAlgebra
    letI := (Localization.awayNatCastMap n f).toAlgebra
    IsScalarTower B (Localization.Away (n : B)) (Localization.Away (n : B')) ∧
      IsLocalization (Algebra.algebraMapSubmonoid B' (Submonoid.powers (n : B)))
        (Localization.Away (n : B')) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  refine ⟨.of_algebraMap_eq fun x ↦ ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply B B' (Localization.Away (n : B'))]
    exact (Localization.awayNatCastMap_algebraMap n f x).symm
  · have h : Algebra.algebraMapSubmonoid B' (Submonoid.powers (n : B)) =
        Submonoid.powers (n : B') := by
      rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers, map_natCast]
    rw [h]
    infer_instance

variable [Finite ι]

/-- The *base change* of a lattice `Λ` in `B[1/n]^ι` along a ring map `f : B →+* B'` in which
`n` is a nonzerodivisor of `B'`: the `B'`-span of the image of `Λ` under the coordinatewise map
`B[1/n]^ι → B'[1/n]^ι` induced by `f`
(`TauCeti.ProjectiveLattice.toSubmodule_awayNatCastBaseChange`). It is
`TauCeti.ProjectiveLattice.baseChange` for the algebra structures defined by `f`. -/
noncomputable def awayNatCastBaseChange (f : B →+* B')
    [FaithfulSMul B' (Localization.Away (n : B'))]
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B')) :=
  letI := f.toAlgebra
  letI := (Localization.awayNatCastMap n f).toAlgebra
  haveI := (awayNatCast_baseChange_instances (n := n) f).1
  haveI := (awayNatCast_baseChange_instances (n := n) f).2
  Λ.baseChange B' (Submonoid.powers (n : B)) (.finitePow ι (.linearMap _ _))

variable (f : B →+* B') [FaithfulSMul B' (Localization.Away (n : B'))]

/-- The base change of a lattice along `f` is the `B'`-span of the image of the lattice under the
coordinatewise map `B[1/n]^ι → B'[1/n]^ι` induced by `f`. -/
@[simp]
theorem toSubmodule_awayNatCastBaseChange
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    (Λ.awayNatCastBaseChange f).toSubmodule =
      Submodule.span B' ((Localization.awayNatCastMap n f).compLeft ι '' Λ) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := (awayNatCast_baseChange_instances (n := n) f).1
  have := (awayNatCast_baseChange_instances (n := n) f).2
  exact toSubmodule_baseChange (B' := B') (Submonoid.powers (n : B)) _ Λ

/-- The coordinatewise image of a vector of a lattice lies in the base change of the lattice. -/
theorem compLeft_mem_awayNatCastBaseChange
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {v : ι → Localization.Away (n : B)} (hv : v ∈ Λ) :
    (Localization.awayNatCastMap n f).compLeft ι v ∈ Λ.awayNatCastBaseChange f := by
  rw [← mem_toSubmodule, toSubmodule_awayNatCastBaseChange]
  exact Submodule.subset_span ⟨v, hv, rfl⟩

omit [Finite ι] [FaithfulSMul B' (Localization.Away (n : B'))] in
/-- The coordinatewise map `B[1/n]^ι → B'[1/n]^ι` induced by `f` is semilinear over `f`. -/
private theorem compLeft_awayNatCastMap_smul (b : B) (v : ι → Localization.Away (n : B)) :
    (Localization.awayNatCastMap n f).compLeft ι (b • v) =
      f b • (Localization.awayNatCastMap n f).compLeft ι v := by
  funext i
  simp [Algebra.smul_def]

/-- Base change along the identity is the identity. -/
@[simp]
theorem awayNatCastBaseChange_id [FaithfulSMul B (Localization.Away (n : B))]
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    Λ.awayNatCastBaseChange (RingHom.id B) = Λ := by
  -- The coordinatewise map induced by the identity is the identity, by definition of `compLeft`.
  rw [← toSubmodule_inj, toSubmodule_awayNatCastBaseChange, Localization.awayNatCastMap_id,
    show ⇑((RingHom.id (Localization.Away (n : B))).compLeft ι) = id from rfl, Set.image_id]
  exact Submodule.span_eq Λ.toSubmodule

/-- If every vector `v` of `Λ` has `s • v ∈ Λ'`, then the same holds for the base changes, with the
image `f s` of `s`. For `s` a power of `n` this says that base change preserves pole bounds. -/
theorem smul_mem_awayNatCastBaseChange
    {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {s : B} (h : ∀ v ∈ Λ, s • v ∈ Λ') {w : ι → Localization.Away (n : B')}
    (hw : w ∈ Λ.awayNatCastBaseChange f) : f s • w ∈ Λ'.awayNatCastBaseChange f := by
  rw [← mem_toSubmodule, toSubmodule_awayNatCastBaseChange] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [← compLeft_awayNatCastMap_smul]
    exact compLeft_mem_awayNatCastBaseChange f (h v hv)
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [smul_add] using add_mem hx hy
  | smul b _ _ hx => simpa only [smul_comm (f s) b] using SMulMemClass.smul_mem b hx

variable [FaithfulSMul B'' (Localization.Away (n : B''))]

/-- Base change along `g ∘ f` is base change along `f` followed by base change along `g`. -/
theorem awayNatCastBaseChange_comp (g : B' →+* B'')
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    Λ.awayNatCastBaseChange (g.comp f) = (Λ.awayNatCastBaseChange f).awayNatCastBaseChange g := by
  have hφ (v : ι → Localization.Away (n : B)) :
      (Localization.awayNatCastMap n (g.comp f)).compLeft ι v =
        (Localization.awayNatCastMap n g).compLeft ι
          ((Localization.awayNatCastMap n f).compLeft ι v) := by
    rw [Localization.awayNatCastMap_comp]
    rfl
  refine le_antisymm (fun w hw ↦ ?_) fun w hw ↦ ?_
  · rw [← mem_toSubmodule, toSubmodule_awayNatCastBaseChange] at hw
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      rw [hφ]
      exact compLeft_mem_awayNatCastBaseChange g (compLeft_mem_awayNatCastBaseChange f hv)
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul b _ _ hx => exact SMulMemClass.smul_mem b hx
  · rw [← mem_toSubmodule, toSubmodule_awayNatCastBaseChange] at hw
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      -- The coordinatewise map induced by `g` is semilinear over `g`, so it carries the span of
      -- the image of `Λ` into the span of the image of `Λ` under the composite.
      rw [SetLike.mem_coe, ← mem_toSubmodule, toSubmodule_awayNatCastBaseChange] at hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨v, hv, rfl⟩ := hx
        rw [← hφ]
        exact compLeft_mem_awayNatCastBaseChange _ hv
      | zero => simp
      | add _ _ _ _ hx hy => simpa using add_mem hx hy
      | smul b _ _ hx =>
        rw [compLeft_awayNatCastMap_smul]
        exact SMulMemClass.smul_mem _ hx
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul b _ _ hx => exact SMulMemClass.smul_mem b hx

/-- The base change of the standard lattice is the standard lattice. -/
@[simp]
theorem awayNatCastBaseChange_standard [FaithfulSMul B (Localization.Away (n : B))] :
    (standard B (Localization.Away (n : B)) ι).awayNatCastBaseChange f =
      standard B' (Localization.Away (n : B')) ι := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := (awayNatCast_baseChange_instances (n := n) f).1
  have := (awayNatCast_baseChange_instances (n := n) f).2
  exact baseChange_standard (B' := B') (Submonoid.powers (n : B)) ι

/-- Base change commutes with the action of the general linear group: the base change of `g • Λ`
is the image of `g` in `GL ι (B'[1/n])` applied to the base change of `Λ`. -/
theorem awayNatCastBaseChange_GL_smul [Fintype ι] [DecidableEq ι]
    (g : GL ι (Localization.Away (n : B)))
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    (g • Λ).awayNatCastBaseChange f =
      GeneralLinearGroup.map (Localization.awayNatCastMap n f) g • Λ.awayNatCastBaseChange f := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := (awayNatCast_baseChange_instances (n := n) f).1
  have := (awayNatCast_baseChange_instances (n := n) f).2
  exact baseChange_GL_smul (B' := B') (Submonoid.powers (n : B)) g Λ

/-- Base change preserves bounds: if `Λ` is bounded by `s`, its base change along `f` is bounded by
`f s`. -/
theorem IsBoundedBy.awayNatCastBaseChange [FaithfulSMul B (Localization.Away (n : B))] {s : B}
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ.IsBoundedBy s) : (Λ.awayNatCastBaseChange f).IsBoundedBy (f s) := by
  rw [isBoundedBy_iff] at h ⊢
  rw [← awayNatCastBaseChange_standard f]
  exact ⟨fun _ hv ↦ smul_mem_awayNatCastBaseChange f h.1 hv,
    fun _ hv ↦ smul_mem_awayNatCastBaseChange f h.2 hv⟩

end TauCeti.ProjectiveLattice
