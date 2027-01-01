/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Inflation
public import TauCeti.GroupTheory.CrossedCocycle.Twist

/-!
# Lifts and deformations of crossed cocycles

Let a monoid `Γ` act on a group `H`, and let `c` be a crossed cocycle. Division by `c` on the right,
`c' ↦ (γ ↦ c' γ * (c γ)⁻¹)`, is a bijection from the crossed cocycles for the original action onto
the crossed cocycles for the action twisted by `c` (`TauCeti.CrossedCocycle.divEquiv`). So the
crossed cocycles near `c` are described by the twisted action.

Let `f : H → H'` be an equivariant homomorphism. The crossed cocycles with the same image as `c`
correspond to the crossed cocycles for the twisted action with values in the kernel of `f`. When `f`
is the reduction modulo an ideal of square zero, the kernel is the Lie algebra with the adjoint
action of the parameter, and this is the description of the first order deformations of a parameter
by one-cocycles.

Consider a crossed cocycle with values in `H'`, and suppose that each of its values has a lift `s γ`
in `H`. The failure of `s` to be a crossed cocycle is a factor system with values in the kernel, on
which `γ` acts through `s γ`. If the factor system is trivial, then the crossed cocycle lifts.

Finally let `Γ` be a group, let `P` be a normal subgroup of `Γ` that acts trivially, and let `d` be
a crossed cocycle on `Γ ⧸ P` with values in `H'`. Suppose that a crossed cocycle `c` on `Γ` with
values in `H` is a lift of the inflation of `d`. Then `d` lifts to a crossed cocycle on `Γ ⧸ P`
exactly when there is a crossed cocycle for the twisted action with values in the kernel that is
equal to the inverse of `c` on `P`. When `Γ` is a free group and `f` is surjective, such a `c`
always exists: choose lifts of the values at the generators. Then the condition on `P` is the
obstruction.

## Main declarations

* `TauCeti.CrossedCocycle.map_eq_map_iff_divEquiv_mem_ker`: equality of two images.
* `TauCeti.CrossedCocycle.exists_map_eq_iff_forall_mem_range`: the image of an injective
  homomorphism.
* `TauCeti.CrossedCocycle.liftEquiv`: the crossed cocycles with a given image.
* `TauCeti.CrossedCocycle.exists_map_eq_of_forall_factorSystem`: a crossed cocycle lifts if the
  factor system of a family of lifts of its values is trivial.
* `TauCeti.CrossedCocycle.exists_map_eq_iff`: the obstruction to a lift on a quotient group.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3 and I.5.4.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.1.
-/

public section

namespace TauCeti.CrossedCocycle

section Monoid

variable {Γ H H' : Type*} [Monoid Γ] [Group H] [Group H'] {α : Γ →* MulAut H} {α' : Γ →* MulAut H'}

/-- Two crossed cocycles have the same image exactly when their quotient has values in the
kernel. -/
theorem map_eq_map_iff_divEquiv_mem_ker (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (c c' : CrossedCocycle α) :
    c'.map f hf = c.map f hf ↔ ∀ γ, c.divEquiv c' γ ∈ f.ker := by
  simp only [divEquiv_apply_apply, MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv,
    mul_inv_eq_one]
  exact ⟨fun h γ ↦ by simpa using congrArg (fun d : CrossedCocycle α' ↦ d γ) h,
    fun h ↦ ext fun γ ↦ by simpa using h γ⟩

/-- Let `f` be an injective equivariant homomorphism. A crossed cocycle comes from a crossed cocycle
with values in the source of `f` exactly when all its values lie in the image of `f`. -/
theorem exists_map_eq_iff_forall_mem_range {f : H →* H'} (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (hinj : Function.Injective f) {c : CrossedCocycle α'} :
    (∃ c' : CrossedCocycle α, c'.map f hf = c) ↔ ∀ γ, c γ ∈ f.range := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c', rfl⟩ γ
    exact ⟨c' γ, (map_apply f hf c' γ).symm⟩
  · choose g hg using h
    exact ⟨⟨g, fun γ δ ↦ hinj (by simp [hg, hf, c.apply_mul])⟩, ext fun γ ↦ by simp [hg]⟩

/-- **Lifts of a crossed cocycle.** The crossed cocycles with the same image as `c` under an
equivariant homomorphism correspond to the crossed cocycles for the action twisted by `c` with
values in the kernel. -/
def liftEquiv (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (c : CrossedCocycle α) :
    {c' : CrossedCocycle α // c'.map f hf = c.map f hf} ≃
      {n : CrossedCocycle c.twistAction // ∀ γ, n γ ∈ f.ker} :=
  c.divEquiv.subtypeEquiv fun c' ↦ map_eq_map_iff_divEquiv_mem_ker f hf c c'

@[simp]
theorem coe_liftEquiv_apply (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (c : CrossedCocycle α) (c' : {c' : CrossedCocycle α // c'.map f hf = c.map f hf}) :
    (liftEquiv f hf c c' : CrossedCocycle c.twistAction) = c.divEquiv c' :=
  (rfl)

@[simp]
theorem coe_liftEquiv_symm_apply (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (c : CrossedCocycle α) (n : {n : CrossedCocycle c.twistAction // ∀ γ, n γ ∈ f.ker}) :
    ((liftEquiv f hf c).symm n : CrossedCocycle α) = c.divEquiv.symm n :=
  (rfl)

/-- **A crossed cocycle lifts if its factor system is trivial.** Let `f` be an equivariant
homomorphism, and let `c` be a crossed cocycle such that each value `c γ` has a lift `s γ`. The
elements `F γ δ = s γ * α γ (s δ) * (s (γ * δ))⁻¹` are a factor system with values in the kernel of
`f`, on which `γ` acts by `x ↦ s γ * α γ x * (s γ)⁻¹`. If it is trivial, then `c` is the image of a
crossed cocycle. The hypothesis `h` can use that `F` is a factor system. -/
theorem exists_map_eq_of_forall_factorSystem {f : H →* H'} (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (c : CrossedCocycle α') {s : Γ → H} (hs : ∀ γ, f (s γ) = c γ)
    (h : ∀ F : Γ → Γ → f.ker, (∀ γ δ, (F γ δ : H) = s γ * α γ (s δ) * (s (γ * δ))⁻¹) →
      (∀ γ δ ε, MonoidHom.kerConj f hf γ (s γ) (F δ ε) * F γ (δ * ε) = F γ δ * F (γ * δ) ε) →
        ∃ t : Γ → f.ker, ∀ γ δ, t γ * MonoidHom.kerConj f hf γ (s γ) (t δ) * F γ δ = t (γ * δ)) :
    ∃ c' : CrossedCocycle α, c'.map f hf = c := by
  obtain ⟨t, ht⟩ := h
    (fun γ δ ↦ ⟨s γ * α γ (s δ) * (s (γ * δ))⁻¹, by
      simp [MonoidHom.mem_ker, hf, hs, c.apply_mul]⟩)
    (fun _ _ ↦ rfl) fun γ δ ε ↦ Subtype.ext (by simp [MonoidHom.coe_kerConj_apply, mul_assoc])
  refine ⟨{ toFun γ := t γ * s γ, map_mul' γ δ := ?_ }, ext fun γ ↦ ?_⟩
  · rw [← ht γ δ]
    simp [MonoidHom.coe_kerConj_apply, mul_assoc]
  · simp [hs, MonoidHom.mem_ker.mp (t γ).property]

end Monoid

section Obstruction

variable {Γ H H' : Type*} [Group Γ] [Group H] [Group H'] {α : Γ →* MulAut H} {α' : Γ →* MulAut H'}
variable {P : Subgroup Γ} [P.Normal] {β : Γ ⧸ P →* MulAut H} {β' : Γ ⧸ P →* MulAut H'}

/-- **The obstruction to a lift.** Let `d` be a crossed cocycle on `Γ ⧸ P` with values in `H'`, and
let `c` be a crossed cocycle on `Γ` whose image in `H'` is the inflation of `d`. Then `d` has a lift
on `Γ ⧸ P` exactly when there is a crossed cocycle for the action twisted by `c` with values in the
kernel that is the inverse of `c` on `P`. -/
theorem exists_map_eq_iff (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (hfβ : ∀ γ x, f (β γ x) = β' γ (f x)) (hα : ∀ γ : Γ, β γ = α γ) (hα' : ∀ γ : Γ, β' γ = α' γ)
    (d : CrossedCocycle β') (c : CrossedCocycle α) (hc : c.map f hf = d.inflate hα') :
    (∃ e : CrossedCocycle β, e.map f hfβ = d) ↔
      ∃ n : CrossedCocycle c.twistAction, (∀ γ, n γ ∈ f.ker) ∧ ∀ p ∈ P, n p = (c p)⁻¹ := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨c.divEquiv (e.inflate hα), (map_eq_map_iff_divEquiv_mem_ker f hf c _).mp ?_,
      fun p hp ↦ ?_⟩
    · rw [hc]
      exact ext fun γ ↦ by simp
    · rw [divEquiv_apply_apply, e.inflate_apply_of_mem hα hp, one_mul]
  · rintro ⟨n, hn, hp⟩
    have h : ∀ p ∈ P, c.divEquiv.symm n p = 1 := fun p h ↦ by
      rw [divEquiv_symm_apply_apply, hp p h, inv_mul_cancel]
    refine ⟨(c.divEquiv.symm n).descend hα h, inflate_injective hα' (ext fun γ ↦ ?_)⟩
    have hd : f (c γ) = d γ := by
      simpa using congrArg (fun x : CrossedCocycle α' ↦ x γ) hc
    simp [MonoidHom.mem_ker.mp (hn γ), hd]

end Obstruction

end TauCeti.CrossedCocycle
