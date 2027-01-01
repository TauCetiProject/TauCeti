/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RepresentationTheory.EquivariantExtension

/-!
# Spherical vectors in coinduced representations under an Iwasawa decomposition

Let `G` be a group with subgroups `H` and `K` satisfying the Iwasawa decomposition
`∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k`. For any `H`-representation `σ : Representation A H W`,
a `K`-fixed vector `f` in the coinduction `σ.coind H.subtype` is uniquely determined by its value
`f 1` at the identity, via `f (h * k) = σ h (f 1)`; conversely, every `(H ∩ K)`-fixed vector
`w : W` extends uniquely to a `K`-fixed vector of `σ.coind H.subtype`.

When `W = A` (a one-dimensional representation of `H`), if a `K`-fixed vector `v₀` with
`v₀ 1 = 1` exists (for instance when `σ` is trivial on `H ∩ K`, by
`Representation.existsUnique_coindV_le_stabilizer_val_one_eq`), the `K`-invariants form the line
`A • v₀`. Consequently, every `G`-equivariant map `Υ : ρ → σ.coind H.subtype` sends every
`K`-fixed vector `x` to `(Υ x 1) • v₀`; and whenever `Υ x 1` is a unit (in particular, nonzero
over a field), the range of `Υ` contains every `K`-fixed vector of `σ.coind H.subtype`, so any
subrepresentation containing a `K`-fixed vector with unit value at `1` contains all `K`-fixed
vectors.

## Main results

* `Representation.coindV_val_mul_of_le_stabilizer`: for a `K`-fixed vector `f` of
  `σ.coind H.subtype`, `f (h * k) = σ h (f 1)` for `h ∈ H` and `k ∈ K`.
* `Representation.coindV_apply_val_of_le_stabilizer`: the value at `g` of a `K`-fixed vector of
  `σ.coind H.subtype` is fixed by `H ∩ g K g⁻¹`.
* `Representation.coindV_eq_of_val_one_eq`: under `H * K = G`, a `K`-fixed vector of
  `σ.coind H.subtype` is uniquely determined by its value at `1`.
* `Representation.exists_coindV_le_stabilizer_val_eq`: for any `g : G`, every vector of `W` fixed by
  `H ∩ g K g⁻¹` is the value at `g` of a `K`-fixed vector of `σ.coind H.subtype` supported on
  `H g K`.
* `Representation.exists_coindV_le_stabilizer_val_one_eq`: every `(H ∩ K)`-fixed vector `w : W`
  extends to a `K`-fixed vector of `σ.coind H.subtype`.
* `Representation.existsUnique_coindV_le_stabilizer_val_one_eq`: under `H * K = G`, every
  `(H ∩ K)`-fixed vector `w : W` extends uniquely to a `K`-fixed vector of `σ.coind H.subtype`.
* `Representation.coindSphericalEquiv`: under `H * K = G`, if `σ` is trivial on `H ∩ K`, evaluation
  at `1` identifies the `K`-invariants of the coinduction with `W`.
* `Representation.coindV_eq_smul_of_val_one_eq_one`: for `σ : Representation A H A`, every
  `K`-fixed vector `f` equals `f 1 • v₀` for any `K`-fixed `v₀` with `v₀ 1 = 1`.
* `Representation.IntertwiningMap.apply_eq_smul_of_val_one_eq_one`: a `G`-equivariant map `Υ` into
  `σ.coind H.subtype` satisfies `Υ x = (Υ x 1) • v₀` for every `K`-fixed vector `x`.
* `Representation.IntertwiningMap.mem_range_toLinearMap_of_isUnit_val_one`: if `Υ x 1` is a unit
  for some `K`-fixed `x`, then every `K`-fixed vector of `σ.coind H.subtype` lies in the range of
  `Υ.toLinearMap`.
* `Subrepresentation.mem_of_le_stabilizer_of_isUnit_val_one`: any subrepresentation of
  `σ.coind H.subtype` containing a `K`-fixed vector with unit value at `1` contains every `K`-fixed
  vector.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §2.4.
-/

public section

namespace Representation

section Algebraic

variable {A G W : Type*} [Semiring A] [Group G] [AddCommMonoid W] [Module A W]
  {H K : Subgroup G} (σ : Representation A H W)

/-- For a `K`-fixed vector `f` of `σ.coind H.subtype`, its value at `h * k` (`h ∈ H`, `k ∈ K`) is
`σ h (f 1)`. -/
theorem coindV_val_mul_of_le_stabilizer {f : σ.coindV H.subtype}
    (hf : K ≤ (σ.coind H.subtype).stabilizer f) (h : H) {k : G} (hk : k ∈ K) :
    f.val (h * k) = σ h (f.val 1) := by
  have hk' : f.val k = f.val 1 := by
    simpa [coe_coind_apply] using congrArg (fun g : σ.coindV H.subtype ↦ g.val 1) (hf hk)
  simpa [hk'] using f.property h k

/-- The value at `g` of a `K`-fixed vector of `σ.coind H.subtype` is fixed by `H ∩ g K g⁻¹`.
Conversely, every vector fixed by `H ∩ g K g⁻¹` is such a value
(`Representation.exists_coindV_le_stabilizer_val_eq`). -/
theorem coindV_apply_val_of_le_stabilizer {f : σ.coindV H.subtype}
    (hf : K ≤ (σ.coind H.subtype).stabilizer f) (g : G) {h : H} (hh : g⁻¹ * h * g ∈ K) :
    σ h (f.val g) = f.val g := by
  have hg := congrArg (fun f : σ.coindV H.subtype ↦ f.val g) (mem_stabilizer.1 (hf hh))
  simp only [coe_coind_apply, mul_assoc, mul_inv_cancel_left] at hg
  exact (f.property h g).symm.trans hg

/-- **Uniqueness of `K`-fixed vectors in coinduction.** Under the Iwasawa decomposition
`H * K = G`, two `K`-fixed vectors of `σ.coind H.subtype` with the same value at `1` are equal. -/
theorem coindV_eq_of_val_one_eq (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {f₁ f₂ : σ.coindV H.subtype} (hf₁ : K ≤ (σ.coind H.subtype).stabilizer f₁)
    (hf₂ : K ≤ (σ.coind H.subtype).stabilizer f₂) (h1 : f₁.val 1 = f₂.val 1) : f₁ = f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  obtain ⟨h, hh, k, hk, rfl⟩ := hHK g
  rw [σ.coindV_val_mul_of_le_stabilizer hf₁ ⟨h, hh⟩ hk,
    σ.coindV_val_mul_of_le_stabilizer hf₂ ⟨h, hh⟩ hk, h1]

/-- **Existence of a `K`-fixed vector in coinduction with prescribed value at `g`.** Every vector
`w : W` fixed by `H ∩ g K g⁻¹` is the value at `g` of a `K`-fixed vector of `σ.coind H.subtype`
supported on `H g K`: its support modulo `H` lies in the image of `g K`. -/
theorem exists_coindV_le_stabilizer_val_eq (g : G) {w : W}
    (hw : ∀ h : H, g⁻¹ * h * g ∈ K → σ h w = w) :
    ∃ f : σ.coindV H.subtype, K ≤ (σ.coind H.subtype).stabilizer f ∧ f.val g = w ∧
      coindSupport f ⊆ (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)) := by
  have hcompat : σ.CosetCompatible H.subtype (fun _ : Unit ↦ g) K (fun _ ↦ w) :=
    (σ.cosetCompatible_iff H.subtype _ K _).2 fun h _ _ hh ↦ hw h hh
  refine ⟨⟨σ.cosetExtension H.subtype (fun _ : Unit ↦ g) K (fun _ ↦ w),
      mem_coindV.2 (σ.cosetExtension_mul_left H.subtype _ K _ hcompat)⟩,
    fun k hk ↦ mem_stabilizer.2 (Subtype.ext (funext fun x ↦
      σ.cosetExtension_mul_right H.subtype _ K _ x hk)),
    σ.cosetExtension_apply_map H.subtype _ K _ hcompat (), ?_⟩
  rw [coindSupport_def]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h, -, hh⟩ := not_not.1 (mt (σ.cosetExtension_eq_zero_of_not_exists _ _ _ _) hx)
  refine ⟨_, ⟨_, QuotientGroup.eq.1 hh, rfl⟩, ?_⟩
  simp [mul_assoc]

/-- **Existence of a `K`-fixed vector in coinduction with prescribed value at `1`.** Every vector
`w : W` fixed by `H ∩ K` is the value at `1` of a `K`-fixed vector of `σ.coind H.subtype`. -/
theorem exists_coindV_le_stabilizer_val_one_eq {w : W}
    (hw : ∀ h : H, (h : G) ∈ K → σ h w = w) :
    ∃ f : σ.coindV H.subtype, K ≤ (σ.coind H.subtype).stabilizer f ∧ f.val 1 = w := by
  obtain ⟨f, hf, h1, -⟩ := σ.exists_coindV_le_stabilizer_val_eq (K := K) 1
    fun h hh ↦ hw h (by simpa using hh)
  exact ⟨f, hf, h1⟩

/-- **Existence and uniqueness of `K`-fixed vectors in coinduction.** Under `H * K = G`, every
vector `w : W` fixed by `H ∩ K` extends uniquely to a `K`-fixed vector of `σ.coind H.subtype`. -/
theorem existsUnique_coindV_le_stabilizer_val_one_eq
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {w : W}
    (hw : ∀ h : H, (h : G) ∈ K → σ h w = w) :
    ∃! f : σ.coindV H.subtype, K ≤ (σ.coind H.subtype).stabilizer f ∧ f.val 1 = w := by
  obtain ⟨f, hf, h1⟩ := σ.exists_coindV_le_stabilizer_val_one_eq hw
  exact ⟨f, ⟨hf, h1⟩, fun f' ⟨hf', h1'⟩ ↦ σ.coindV_eq_of_val_one_eq hHK hf' hf (h1'.trans h1.symm)⟩

end Algebraic

section SphericalLine

section

variable {A G W : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]
  {H K : Subgroup G} (σ : Representation A H W)
  (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) (hσ : ∀ h : H, (h : G) ∈ K → σ h = 1)

/-- For `G = H K` and `σ` trivial on `H ∩ K`, evaluation at the identity identifies the
`K`-fixed submodule of the coinduced representation with the space of `σ`. -/
noncomputable def coindSphericalEquiv :
    ↥(weightSpace ((σ.coind H.subtype).comp K.subtype) 1) ≃ₗ[A] W :=
  LinearEquiv.ofBijective ((σ.coindEvalOne H.subtype).toLinearMap.domRestrict _) <| by
    constructor
    · intro f g he
      simp only [LinearMap.domRestrict_apply, IntertwiningMap.toLinearMap_apply,
        coindEvalOne_apply] at he
      exact Subtype.ext (σ.coindV_eq_of_val_one_eq hHK
        (mem_weightSpace_comp_subgroup_subtype_one_iff.1 f.property)
        (mem_weightSpace_comp_subgroup_subtype_one_iff.1 g.property) he)
    · intro a
      have hfix (h : H) (hh : (h : G) ∈ K) : σ h a = a := by rw [hσ h hh, one_apply_eq_self]
      obtain ⟨f, hf, he⟩ := σ.exists_coindV_le_stabilizer_val_one_eq hfix
      exact ⟨⟨f, mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun _ hk ↦ hf hk⟩,
        (σ.coindEvalOne_apply H.subtype f).trans he⟩

@[simp]
theorem coindSphericalEquiv_apply (f : ↥(weightSpace ((σ.coind H.subtype).comp K.subtype) 1)) :
    σ.coindSphericalEquiv hHK hσ f = f.val.val 1 :=
  σ.coindEvalOne_apply H.subtype f.val

@[simp]
theorem coindSphericalEquiv_symm_apply_one (a : W) :
    ((σ.coindSphericalEquiv hHK hσ).symm a).val.val 1 = a :=
  (σ.coindSphericalEquiv_apply hHK hσ _).symm.trans (LinearEquiv.apply_symm_apply _ _)

/-- The spherical vector with prescribed value `a` at `1` takes the value `σ h a` at `h * k`. -/
theorem coindSphericalEquiv_symm_apply_mul (a : W) (h : H) {k : G} (hk : k ∈ K) :
    ((σ.coindSphericalEquiv hHK hσ).symm a).val.val (h * k) = σ h a := by
  rw [σ.coindV_val_mul_of_le_stabilizer
    (mem_weightSpace_comp_subgroup_subtype_one_iff.1
      ((σ.coindSphericalEquiv hHK hσ).symm a).property) h hk,
    coindSphericalEquiv_symm_apply_one]

end

variable {A G : Type*} [Semiring A] [Group G] {H K : Subgroup G} (σ : Representation A H A)

/-- **One-dimensionality of the spherical line.** For a one-dimensional representation
`σ : Representation A H A` and `H * K = G`, every `K`-fixed vector `f` of `σ.coind H.subtype`
is the scalar multiple `f 1 • v₀` of any `K`-fixed vector `v₀` with `v₀ 1 = 1`. -/
theorem coindV_eq_smul_of_val_one_eq_one (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {v₀ f : σ.coindV H.subtype} (hv₀ : K ≤ (σ.coind H.subtype).stabilizer v₀)
    (hv₀1 : v₀.val 1 = 1) (hf : K ≤ (σ.coind H.subtype).stabilizer f) :
    f = f.val 1 • v₀ :=
  σ.coindV_eq_of_val_one_eq hHK hf (hv₀.trans ((σ.coind H.subtype).le_stabilizer_smul _ v₀))
    (by simp [hv₀1])

end SphericalLine

section Intertwining

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H K : Subgroup G} {ρ : Representation A G V} {σ : Representation A H A}

/-- Under `H * K = G`, if `v₀` is a `K`-fixed vector of `σ.coind H.subtype` with `v₀ 1 = 1`, a
`G`-equivariant map `Υ : ρ → σ.coind H.subtype` sends every `K`-fixed vector `x` to
`(Υ x 1) • v₀`. -/
theorem IntertwiningMap.apply_eq_smul_of_val_one_eq_one
    (Υ : ρ.IntertwiningMap (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {v₀ : σ.coindV H.subtype}
    (hv₀ : K ≤ (σ.coind H.subtype).stabilizer v₀) (hv₀1 : v₀.val 1 = 1)
    {x : V} (hx : K ≤ ρ.stabilizer x) :
    Υ x = (Υ x).val 1 • v₀ :=
  σ.coindV_eq_smul_of_val_one_eq_one hHK hv₀ hv₀1 (hx.trans (Υ.stabilizer_le x))

/-- **Spherical line in the image of an intertwiner.** Under `H * K = G`, if a `G`-equivariant map
`Υ : ρ → σ.coind H.subtype` takes a unit value at `1` on some `K`-fixed vector `x`, then every
`K`-fixed vector of `σ.coind H.subtype` lies in the range of `Υ.toLinearMap`. -/
theorem IntertwiningMap.mem_range_toLinearMap_of_isUnit_val_one
    (Υ : ρ.IntertwiningMap (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {x : V} (hx : K ≤ ρ.stabilizer x) (hu : IsUnit ((Υ x).val 1))
    {f : σ.coindV H.subtype} (hf : K ≤ (σ.coind H.subtype).stabilizer f) :
    f ∈ LinearMap.range Υ.toLinearMap := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨(f.val 1 * (u⁻¹ : Aˣ)) • x, ?_⟩
  rw [IntertwiningMap.toLinearMap_apply]
  refine σ.coindV_eq_of_val_one_eq hHK
    ((hx.trans (ρ.le_stabilizer_smul _ x)).trans (Υ.stabilizer_le _)) hf ?_
  simp [map_smul, ← hu, mul_assoc]

end Intertwining

end Representation

namespace Subrepresentation

variable {A G : Type*} [Semiring A] [Group G] {H K : Subgroup G} {σ : Representation A H A}

/-- **Subrepresentation spherical-line containment.** Under `H * K = G`, if a subrepresentation `M`
of `σ.coind H.subtype` contains a `K`-fixed vector whose value at `1` is a unit, then `M` contains
every `K`-fixed vector of `σ.coind H.subtype`. -/
theorem mem_of_le_stabilizer_of_isUnit_val_one (M : Subrepresentation (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {f₀ : σ.coindV H.subtype} (hf₀M : f₀ ∈ M)
    (hf₀ : K ≤ (σ.coind H.subtype).stabilizer f₀) (hu : IsUnit (f₀.val 1))
    {f : σ.coindV H.subtype} (hf : K ≤ (σ.coind H.subtype).stabilizer f) : f ∈ M := by
  obtain ⟨⟨x, hxM⟩, hx⟩ := M.subtype.mem_range_toLinearMap_of_isUnit_val_one hHK
    (x := ⟨f₀, hf₀M⟩) (by simpa [Subrepresentation.stabilizer_toRepresentation] using hf₀)
    (by simpa using hu) hf
  simpa [← hx] using hxM

end Subrepresentation
